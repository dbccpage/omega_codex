import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.CommonEmbeddingField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightBounds
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace CosetFibreLabels
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily FibreLabelReflection ComplexConjugationSwap AntiInvariantWeights

section gen
variable {N k : ℕ} [NeZero N] [NeZero k] {L M M'' : Fld} {σM : Fin N → G} {σ₂ : Fin k → G} {β : Type}

theorem map_cosetIndexOf_prod_fibre (hLM : L ≤ M) (hMM : M ≤ M'') (h1 : IsCosetRepresentativeSystem L M σM) (h2 : IsCosetRepresentativeSystem M M'' σ₂) (T : G → G)
    (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L)
    (hT2 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, (T a)⁻¹ * T b ∈ Gal M'' → a⁻¹ * b ∈ Gal M'')
    (hT3 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, a⁻¹ * b ∈ Gal M → (T a)⁻¹ * T b ∈ Gal M)
    (f : Fin N × Fin k → β) (i : Fin N) :
    Finset.univ.val.map (fun y => f (cosetIndexOf (SemistableCompatibility.productCosetRepresentatives σM σ₂) (Gal M'') (T (SemistableCompatibility.productCosetRepresentatives σM σ₂ (i, y))))) =
      Finset.univ.val.map (fun y => f (cosetIndexOf σM (Gal M) (T (σM i)), y)) := by
  have hr := cosetRepresentatives_prod hLM hMM h1 h2
  have hbij := perm_bij (hLM.trans hMM) hr T hT1 hT2
  let g : Fin k → Fin k := fun y => (cosetIndexOf (SemistableCompatibility.productCosetRepresentatives σM σ₂) (Gal M'') (T (SemistableCompatibility.productCosetRepresentatives σM σ₂ (i, y)))).2
  have hg : Function.Bijective g := by
    refine Finite.injective_iff_bijective.1 fun y y' e => ?_
    have : (i, y) = (i, y') := hbij.1 (Prod.ext (by
      simp only
      rw [fst_xOf hLM hMM h1 h2 T hT1 hT3, fst_xOf hLM hMM h1 h2 T hT1 hT3]) e)
    exact (Prod.mk.inj this).2
  have hf : ∀ y, f (cosetIndexOf (SemistableCompatibility.productCosetRepresentatives σM σ₂) (Gal M'') (T (SemistableCompatibility.productCosetRepresentatives σM σ₂ (i, y)))) =
      f (cosetIndexOf σM (Gal M) (T (σM i)), g y) := by
    intro y; congr 1; exact Prod.ext (fst_xOf hLM hMM h1 h2 T hT1 hT3 i y) rfl
  simp_rw [hf]
  exact map_univ_comp_equiv (Equiv.ofBijective g hg) (fun y => f (cosetIndexOf σM (Gal M) (T (σM i)), y))

theorem swap_fib {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X × Y → β) (a b : X × Y)
    (hab : a.1 = b.1) (i : X) :
    Finset.univ.val.map (fun y => f (Equiv.swap a b (i, y))) = Finset.univ.val.map (fun y => f (i, y)) := by
  let e : Y ≃ Y := if a.1 = i then Equiv.swap a.2 b.2 else Equiv.refl Y
  have key : ∀ y, Equiv.swap a b (i, y) = (i, e y) := by
    intro y
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at hab
    subst hab
    by_cases hi : a1 = i
    · subst hi
      simp only [e, if_true]
      by_cases h1 : y = a2
      · subst h1; simp
      · by_cases h2 : y = b2
        · subst h2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2]), Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp only [e, if_neg hi, Equiv.refl_apply]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hi]) (by simp [Ne.symm hi])
  simp_rw [key]
  exact map_univ_comp_equiv e (fun y => f (i, y))

end gen

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem cosetReps_eq_prod : sg d = SemistableCompatibility.productCosetRepresentatives d.σa d.σb := rfl

theorem base_fib (r0 : Qb →+* Ql p) (i : Fin d.c) :
    Finset.univ.val.map (fun y => base d r0 (i, y)) = tgt d := by
  unfold base
  by_cases h : swp d r0
  · simp only [if_pos h, ← enc_eF_eq_neg_snd]
    rw [map_univ_comp_equiv (eF d) (enc d), map_enc_univ_eq_tgt]
  · simp only [if_neg h]
    exact map_enc_univ_eq_tgt d

theorem map_lab_fibre_eq_tgt (r0 : Qb →+* Ql p) (i : Fin d.c) :
    Finset.univ.val.map (fun y => LabelIndexData.lab d r0 (i, y)) = tgt d := by
  unfold LabelIndexData.lab
  by_cases h : ∃ T, isEmbeddingOfTriple d r0 T
  · simp only [dif_pos h]
    unfold tripleEmbeddingLabel₂
    by_cases hc : (Classical.choose h).2.1.1 = (Classical.choose h).2.2.1 ∧
        cyclicOrbitSum d (base d r0) (Classical.choose h).1 (Classical.choose h).2.1 =
          cyclicOrbitSum d (base d r0) (Classical.choose h).1 (Classical.choose h).2.2
    · simp only [if_pos hc]
      rw [swap_fib (base d r0) _ _ hc.1 i, base_fib]
    · simp only [if_neg hc]
      exact base_fib d r0 i
  · simp only [dif_neg h]
    exact base_fib d r0 i

end CosetFibreLabels
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace CosetFibreTransport
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily FibreLabelReflection ComplexConjugationSwap AntiInvariantWeights CosetFibreLabels

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem map_label_fibre_eq (r0 : Qb →+* Ql p) {k : G} (hk : k ∈ Gal d.L) {g0 : G} (hg0 : g0 ∈ Gal (kp d.L)) (i : Fin d.c) :
    Finset.univ.val.map (fun y => LabelIndexData.lab d r0 (cosetIndexOf (sg d) (Gal d.M) (k * (g0 * sg d (i, y) * g0⁻¹)))) = tgt d := by
  have hT1 : ∀ a ∈ Gal d.L, k * (g0 * a * g0⁻¹) ∈ Gal d.L := fun a ha => mul_mem hk (conj_mem_gal_of_mem_totallyReal d hg0 ha)
  have hT2 : ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, (k * (g0 * a * g0⁻¹))⁻¹ * (k * (g0 * b * g0⁻¹)) ∈ Gal d.M →
      a⁻¹ * b ∈ Gal d.M := by
    intro a _ b _ h
    have e : (k * (g0 * a * g0⁻¹))⁻¹ * (k * (g0 * b * g0⁻¹)) = g0 * (a⁻¹ * b) * g0⁻¹ := by group
    rw [e] at h
    have := conj_mem_gal_M d (inv_mem hg0) h
    simpa [mul_assoc] using this
  have hT3 : ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, a⁻¹ * b ∈ Gal d.K →
      (k * (g0 * a * g0⁻¹))⁻¹ * (k * (g0 * b * g0⁻¹)) ∈ Gal d.K := by
    intro a _ b _ h
    have e : (k * (g0 * a * g0⁻¹))⁻¹ * (k * (g0 * b * g0⁻¹)) = g0 * (a⁻¹ * b) * g0⁻¹ := by group
    rw [e]; exact conj_mem_gal_K d hg0 h
  exact (map_cosetIndexOf_prod_fibre (hLK d) d.le d.f1.cosetRepresentatives d.r2 (fun a => k * (g0 * a * g0⁻¹)) hT1 hT2 hT3 (LabelIndexData.lab d r0) i).trans
    (map_lab_fibre_eq_tgt d r0 _)

theorem cosetRep_mem_gal (x : TowerCosetIndex d) : sg d x ∈ Gal d.L := (isCosetRepresentativeSystem_embeddingField d).1 x

theorem cjL {a : G} (ha : a ∈ Gal d.L) : ComplexConjugationSwap.cj⁻¹ * a * ComplexConjugationSwap.cj ∈ Gal d.L := by
  simpa using conj_mem_gal_of_mem_totallyReal d (inv_mem (complexConj_mem_gal_realSubfield₂ _)) ha

theorem pos_fib {j : Qb →+* Ql p} (hj : isOverPositivePlace d j) (i : Fin d.c) :
    Finset.univ.val.map (fun y => vv d (j.comp (sg d (i, y) : Qb →+* Qb))) = tgt d := by
  have e : ∀ y, vv d (j.comp (sg d (i, y) : Qb →+* Qb)) =
      LabelIndexData.lab d (rho d j) (cosetIndexOf (sg d) (Gal d.M) (galoisFactorOfEmbedding₂ d j * (1 * sg d (i, y) * 1⁻¹))) := by
    intro y
    have ha := cosetRep_mem_gal d (i, y)
    rw [vv, if_pos ((isOverPositivePlace_comp d j ha).2 hj)]
    unfold positiveEmbeddingLabel xo
    rw [rho_comp d j ha, galoisFactorOfEmbedding_comp₃ d j ha]
    simp
  simp_rw [e]
  exact map_label_fibre_eq d _ (mem_gal_and_eq_comp_representative d j).1 (one_mem _) i

theorem neg_fib {j : Qb →+* Ql p} (hj : ¬ isOverPositivePlace d j) (i : Fin d.c) :
    Finset.univ.val.map (fun y => vv d (j.comp (sg d (i, y) : Qb →+* Qb))) = tgt d := by
  set j' := j.comp (ComplexConjugationSwap.cj : Qb →+* Qb)
  have e : ∀ y, vv d (j.comp (sg d (i, y) : Qb →+* Qb)) =
      -LabelIndexData.lab d (rho d j') (cosetIndexOf (sg d) (Gal d.M) (galoisFactorOfEmbedding₂ d j' * (ComplexConjugationSwap.cj⁻¹ * sg d (i, y) * ComplexConjugationSwap.cj⁻¹⁻¹))) := by
    intro y
    have ha := cosetRep_mem_gal d (i, y)
    rw [vv, if_neg (fun h => hj ((isOverPositivePlace_comp d j ha).1 h)), comp_complexConj_eq]
    unfold positiveEmbeddingLabel xo
    rw [rho_comp d j' (cjL d ha), galoisFactorOfEmbedding_comp₃ d j' (cjL d ha), inv_inv]
  simp_rw [e]
  have h2 : Finset.univ.val.map (fun y => -LabelIndexData.lab d (rho d j') (cosetIndexOf (sg d) (Gal d.M)
      (galoisFactorOfEmbedding₂ d j' * (ComplexConjugationSwap.cj⁻¹ * sg d (i, y) * ComplexConjugationSwap.cj⁻¹⁻¹)))) = (Finset.univ.val.map (fun y => LabelIndexData.lab d (rho d j')
      (cosetIndexOf (sg d) (Gal d.M) (galoisFactorOfEmbedding₂ d j' * (ComplexConjugationSwap.cj⁻¹ * sg d (i, y) * ComplexConjugationSwap.cj⁻¹⁻¹))))).map (fun v => -v) := by
    rw [Multiset.map_map]; rfl
  rw [h2, map_label_fibre_eq d _ (mem_gal_and_eq_comp_representative d j').1 (inv_mem (complexConj_mem_gal_realSubfield₂ _)) i, tgt_neg]

def uP (P : Ideal Zb) (i : Fin d.c) : ℤ :=
  if liesOverChosenPlace d.L P then (placeUnderNumber d.L d.K d.σa ((d.σa i)⁻¹ • P) : ℤ)
  else -(placeUnderNumber d.L d.K d.σa ((ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj)⁻¹ • (ComplexConjugationSwap.cj⁻¹ • P)) : ℤ)

theorem representative_eq_mul (x : TowerCosetIndex d) : sg d x = d.σa x.1 * d.σb x.2 := rfl

theorem uu_comp_sg_eq_uP {j : Qb →+* Ql p} (i : Fin d.c) (y : Fin (2 * d.m)) :
    uu d (j.comp (sg d (i, y) : Qb →+* Qb)) = uP d (idealOfEmbedding j) i := by
  have ha := cosetRep_mem_gal d (i, y)
  have hb : d.σb y ∈ Gal d.K := d.r2.1 y
  unfold uu uP
  by_cases hj : isOverPositivePlace d j
  · rw [if_pos ((isOverPositivePlace_comp d j ha).2 hj), if_pos (show liesOverChosenPlace d.L (idealOfEmbedding j) from hj)]
    unfold upos
    rw [idealOfEmbedding_comp, representative_eq_mul, mul_inv_rev, mul_smul, placeUnderNumber_smul (hLK d) _ (inv_mem hb)]
  · rw [if_neg (fun h => hj ((isOverPositivePlace_comp d j ha).1 h)), if_neg (show ¬ liesOverChosenPlace d.L (idealOfEmbedding j) from hj), comp_complexConj_eq]
    unfold upos
    have e : (ComplexConjugationSwap.cj⁻¹ * sg d (i, y) * ComplexConjugationSwap.cj) = (ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj) * (ComplexConjugationSwap.cj⁻¹ * d.σb y * ComplexConjugationSwap.cj) := by rw [representative_eq_mul]; group
    have hb' : ComplexConjugationSwap.cj⁻¹ * d.σb y * ComplexConjugationSwap.cj ∈ Gal d.K := by simpa using conj_mem_gal_K d (inv_mem (complexConj_mem_gal_realSubfield₂ _)) hb
    rw [idealOfEmbedding_comp, idealOfEmbedding_comp, e, mul_inv_rev, mul_smul, placeUnderNumber_smul (hLK d) _ (inv_mem hb')]

end CosetFibreTransport
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace LabelLocalitySeparation
open LabelIndexData

def LabelWeightLocality : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : LabellingData p),
  AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {uu d j}) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {(vv d j).1}) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {(vv d j).2}) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ u : Fin d.c → ℤ, Function.Injective u ∧
    (∀ j, PadicHodge.Ind j P → ∀ i, (∀ y, uu d (j.comp (prG d.σa d.σb (i, y) : Qb →+* Qb)) = u i) ∧
      (Finset.univ.val.map fun y => ((vv d (j.comp (prG d.σa d.σb (i, y) : Qb →+* Qb))).1,
        (vv d (j.comp (prG d.σa d.σb (i, y) : Qb →+* Qb))).2)) =
        ((Multiset.range d.m).map fun l : ℕ => 2 * (l : ℤ) - (d.m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)) ∧
    ∃ j₁ j₂, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
      ∀ x, (vv d (j₂.comp (prG d.σa d.σb x : Qb →+* Qb))).2 = -(vv d (j₁.comp (prG d.σa d.σb x : Qb →+* Qb))).2

def LabelSeparation : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : LabellingData p) (a b e : ℤ), 0 < b → b * (2 * d.m) * (d.c * (2 * d.m) : ℕ) < e →
  WeightsSeparateCycles d.L d.K d.M (d.c * (2 * d.m)) fun j => a * uu d j + b * (vv d j).1 + e * (vv d j).2

end LabelLocalitySeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace PlaceLabelInjectivity
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily FibreLabelReflection ComplexConjugationSwap AntiInvariantWeights CosetFibreLabels CosetFibreTransport

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem uP_inj {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : Function.Injective (uP d P) := by
  unfold uP
  by_cases hpos : liesOverChosenPlace d.L P
  · simp only [if_pos hpos]
    intro i i' e
    exact placeUnderNumber_injective (hLK d) d.f1.cosetRepresentatives d.f1.gal (d.f1.spl P hP (Or.inr hp)).2 (Nat.cast_injective e)
  · simp only [if_neg hpos]
    have h2 := smul_isMaximal_and_prime_mem hP hp ComplexConjugationSwap.cj⁻¹
    let π : Fin d.c → Fin d.c := fun i => cosetIndexOf d.σa (Gal d.K) (ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj)
    have key : ∀ i, placeUnderNumber d.L d.K d.σa ((ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj)⁻¹ • (ComplexConjugationSwap.cj⁻¹ • P)) =
        placeUnderNumber d.L d.K d.σa ((d.σa (π i))⁻¹ • (ComplexConjugationSwap.cj⁻¹ • P)) := by
      intro i
      have hk := cosetIndexOf_spec d.f1.cosetRepresentatives (cjL d (d.f1.cosetRepresentatives.1 i))
      have e1 : (ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj)⁻¹ =
          ((d.σa (π i))⁻¹ * (ComplexConjugationSwap.cj⁻¹ * d.σa i * ComplexConjugationSwap.cj))⁻¹ * (d.σa (π i))⁻¹ := by group
      rw [e1, mul_smul, placeUnderNumber_smul (hLK d) _ (inv_mem hk)]
    have hπ : Function.Injective π := by
      refine (perm_bij (hLK d) d.f1.cosetRepresentatives (fun a => ComplexConjugationSwap.cj⁻¹ * a * ComplexConjugationSwap.cj) (fun a ha => cjL d ha) ?_).1
      intro a _ b _ h
      have e : (ComplexConjugationSwap.cj⁻¹ * a * ComplexConjugationSwap.cj)⁻¹ * (ComplexConjugationSwap.cj⁻¹ * b * ComplexConjugationSwap.cj) = ComplexConjugationSwap.cj⁻¹ * (a⁻¹ * b) * ComplexConjugationSwap.cj := by
        group
      rw [e] at h
      simpa [mul_assoc] using conj_mem_gal_K d (complexConj_mem_gal_realSubfield₂ _) h
    intro i i' e
    have e' := Nat.cast_injective (neg_injective e)
    rw [key, key] at e'
    exact hπ (placeUnderNumber_injective (hLK d) d.f1.cosetRepresentatives d.f1.gal (d.f1.spl _ h2.1 (Or.inr h2.2)).2 e')

def t0 : Fin (kk d) := ⟨0, by unfold kk; omega⟩
def t1 : Fin (kk d) := ⟨1, by unfold kk; omega⟩

theorem label_comp_eq_base {P : Ideal Zb} (hP : isPositivePlaceOverP d P) (t : Fin (kk d)) (ht : t.val < 2) {a : G} (ha : a ∈ Gal d.L) :
    vv d ((numberedEmbedding₂ d (orbitRepIdeal d.L P) t).comp (a : Qb →+* Qb)) = base d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) (cosetIndexOf (sg d) (Gal d.M) a) := by
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hP.1 hP.2.1
  have hind := numberedEmbedding_induces₂ d hR.1 hR.2 t
  have hpos : isOverPositivePlace d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) := by
    unfold isOverPositivePlace; rw [idealOfEmbedding_eq hind]
    obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L P
    have h3 := hP.2.2
    rw [e] at h3
    exact (liesOverChosenPlace_smul_of_mem_gal d.f0.fdL.1 hg).1 h3
  rw [vv, if_pos ((isOverPositivePlace_comp d _ ha).2 hpos), vpos_comp_eq_lab_of_spcl d ⟨P, hP, t, rfl⟩ ha, lab_eq_base_of_lt_two d hP t ht]

theorem jv2 {P : Ideal Zb} (hP : isPositivePlaceOverP d P) {a : G} (ha : a ∈ Gal d.L) :
    (vv d ((numberedEmbedding₂ d (orbitRepIdeal d.L P) (t1 d)).comp (a : Qb →+* Qb))).2 =
      -(vv d ((numberedEmbedding₂ d (orbitRepIdeal d.L P) (t0 d)).comp (a : Qb →+* Qb))).2 := by
  rw [label_comp_eq_base d hP (t1 d) (by simp [t1]) ha, label_comp_eq_base d hP (t0 d) (by simp [t0]) ha]
  unfold base
  rw [if_pos ((swp_numberedEmbedding_iff_eq_one d hP (t1 d)).2 rfl), if_neg (fun h => by have := (swp_numberedEmbedding_iff_eq_one d hP (t0 d)).1 h; simp [t0] at this)]

theorem vv_comp_cj_inv (τ : Qb →+* Ql p) : vv d (τ.comp ((ComplexConjugationSwap.cj⁻¹ : G) : Qb →+* Qb)) = -vv d τ := by
  have e : τ.comp ((ComplexConjugationSwap.cj⁻¹ : G) : Qb →+* Qb) =
      (τ.comp (ComplexConjugationSwap.cj : Qb →+* Qb)).comp (((ComplexConjugationSwap.cj * ComplexConjugationSwap.cj)⁻¹ : G) : Qb →+* Qb) := by
    rw [SemistableCompatibility.EmbeddingIndexInjective.comp_mul]; congr 2; group
  rw [e, vv_comp_of_mem_gal_M d _ (inv_mem (complexConj_mul_self_mem_gal d)), vv_comp_cj_eq_neg]

end PlaceLabelInjectivity

namespace LabelLocalitySeparation
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily FibreLabelReflection ComplexConjugationSwap AntiInvariantWeights CosetFibreLabels CosetFibreTransport PlaceLabelInjectivity

theorem labelWeightLocality_holds : LabelWeightLocality := by
  intro p _ d
  refine ⟨wOk_uu d, wOk_vv_fst d, wOk_vv_snd d, fun P hP hp => ⟨uP d P, uP_inj d hP hp, fun j hj i => ⟨fun y => ?_, ?_⟩, ?_⟩⟩
  · have h := uu_comp_sg_eq_uP d (j := j) i y
    rw [idealOfEmbedding_eq hj] at h
    exact h
  · simp only [Prod.mk.eta]
    by_cases hpos : isOverPositivePlace d j
    · exact pos_fib d hpos i
    · exact neg_fib d hpos i
  · by_cases hpos : liesOverChosenPlace d.L P
    · have hr : isPositivePlaceOverP d P := ⟨hP, hp, hpos⟩
      have hR := orbitRepIdeal_isMaximal_and_mem d.L hP hp
      obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L P
      have ind : ∀ t, PadicHodge.Ind ((numberedEmbedding₂ d (orbitRepIdeal d.L P) t).comp ((g⁻¹ : G) : Qb →+* Qb)) P := by
        intro t
        have h := LarsenPink.Ind.comp (numberedEmbedding_induces₂ d hR.1 hR.2 t) g⁻¹
        rwa [inv_inv, ← e] at h
      refine ⟨_, _, ind (t0 d), ind (t1 d), fun x => ?_⟩
      rw [SemistableCompatibility.EmbeddingIndexInjective.comp_mul, SemistableCompatibility.EmbeddingIndexInjective.comp_mul]
      exact jv2 d hr (mul_mem (inv_mem hg) (cosetRep_mem_gal d x))
    · have h2 := smul_isMaximal_and_prime_mem hP hp ComplexConjugationSwap.cj⁻¹
      have hpos' : liesOverChosenPlace d.L (ComplexConjugationSwap.cj⁻¹ • P) :=
        (liesOverChosenPlace_smul_iff_not d.f0.fdL.1 (d.f0.spl _ hP (Or.inr hp)).1 (d.f0.spl _ h2.1 (Or.inr h2.2)).1
          (inv_mem (complexConj_mem_gal_realSubfield₂ _)) fun h => cj_notMem_gal_L d (by simpa using inv_mem h)).2 hpos
      have hr : isPositivePlaceOverP d (ComplexConjugationSwap.cj⁻¹ • P) := ⟨h2.1, h2.2, hpos'⟩
      have hR := orbitRepIdeal_isMaximal_and_mem d.L h2.1 h2.2
      obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L (ComplexConjugationSwap.cj⁻¹ • P)
      have ind : ∀ t, PadicHodge.Ind ((numberedEmbedding₂ d (orbitRepIdeal d.L (ComplexConjugationSwap.cj⁻¹ • P)) t).comp ((g⁻¹ * ComplexConjugationSwap.cj⁻¹ : G) : Qb →+* Qb)) P := by
        intro t
        have h := LarsenPink.Ind.comp (numberedEmbedding_induces₂ d hR.1 hR.2 t) (g⁻¹ * ComplexConjugationSwap.cj⁻¹)
        rwa [mul_inv_rev, inv_inv, inv_inv, mul_smul, ← e, smul_inv_smul] at h
      refine ⟨_, _, ind (t0 d), ind (t1 d), fun x => ?_⟩
      rw [show prG d.σa d.σb x = sg d x from rfl]
      have e2 : ∀ t, ((numberedEmbedding₂ d (orbitRepIdeal d.L (ComplexConjugationSwap.cj⁻¹ • P)) t).comp ((g⁻¹ * ComplexConjugationSwap.cj⁻¹ : G) : Qb →+* Qb)).comp
          (sg d x : Qb →+* Qb) = ((numberedEmbedding₂ d (orbitRepIdeal d.L (ComplexConjugationSwap.cj⁻¹ • P)) t).comp
          ((g⁻¹ * (ComplexConjugationSwap.cj⁻¹ * sg d x * ComplexConjugationSwap.cj) : G) : Qb →+* Qb)).comp ((ComplexConjugationSwap.cj⁻¹ : G) : Qb →+* Qb) := by
        intro t
        rw [SemistableCompatibility.EmbeddingIndexInjective.comp_mul, SemistableCompatibility.EmbeddingIndexInjective.comp_mul]
        congr 2; group
      rw [e2 (t1 d), e2 (t0 d), vv_comp_cj_inv, vv_comp_cj_inv, Prod.snd_neg, Prod.snd_neg,
        jv2 d hr (mul_mem (inv_mem hg) (cjL d (cosetRep_mem_gal d x)))]

end LabelLocalitySeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace FieldEnlargementLabel

theorem embeddingLabelsGiveWeights_of (hL : LabelLocalitySeparation.LabelWeightLocality) (hS : LabelLocalitySeparation.LabelSeparation) : EmbeddingLabelsGiveWeights := by
  intro p c m _ M₁ L₀ M₀ σa σb B₀ hm f1 r2 f0 le emb
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; obtain ⟨i, -, -⟩ := f1.cosetRepresentatives.2 1 (one_mem _); exact i.elim0
    · exact h
  let d : LabelIndexData.LabellingData p := ⟨c, m, L₀, M₁ ⊔ L₀, M₀, σa, σb, B₀, hc, hm, f1, r2, f0, le, emb⟩
  obtain ⟨w1, w2, w3, hloc⟩ := hL p d
  exact ⟨LabelIndexData.uu d, fun j => (LabelIndexData.vv d j).1, fun j => (LabelIndexData.vv d j).2,
    ⟨w1, w2, w3, hloc, fun a b e hb he => hS p d a b e hb he⟩⟩

end FieldEnlargementLabel
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace DeRhamFieldsAndCharacters

theorem existsFieldsAndWeights_of_labels (hE : FieldEnlargementLabel.ExistsFieldsWithManyEmbeddings) (hL : FieldEnlargementLabel.EmbeddingLabelsGiveWeights) : ExistsFieldsAndWeights₂ := by
  intro H p c m _ L M₁ Y σ₁ B₀ hm hF hav hMY
  obtain ⟨L₀, M₀, nf, σa, σb, cl, he⟩ := hE H p c m L M₁ Y σ₁ B₀ hm hF hav hMY
  obtain ⟨bu, bg, bd, w⟩ := hL p c m M₁ L₀ M₀ σa σb B₀ hm cl.2.2.2.2.1 cl.2.2.2.2.2.1 cl.2.2.2.2.2.2 cl.2.2.2.1 he
  exact ⟨L₀, M₀, nf, σa, σb, bu, bg, bd, cl, w⟩

end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace WeightSumAbsBound

theorem pow_mod {L M : Fld} (hg : GalOver L M) {g h : G} (hgL : g ∈ Gal L) (hh : h ∈ Gal M) (t : ℕ) :
    (g ^ t)⁻¹ * (g * h) ^ t ∈ Gal M := by
  induction t with
  | zero => simp [one_mem]
  | succ t ih =>
    have e : (g ^ (t + 1))⁻¹ * (g * h) ^ (t + 1) = (g⁻¹ * ((g ^ t)⁻¹ * (g * h) ^ t) * g⁻¹⁻¹) * h := by
      rw [pow_succ, pow_succ]; group
    rw [e]
    exact mul_mem (hg.2 _ (inv_mem hgL) _ ih) hh

theorem conj_mem {L M : Fld} (hg : GalOver L M) {s k : G} (hs : s ∈ Gal L) (hk : k ∈ Gal M) :
    s⁻¹ * k * s ∈ Gal M := by
  have := hg.2 _ (inv_mem hs) _ hk
  simpa using this

variable {L M : Fld} {I : Type} [Fintype I] [Nonempty I] {σ : I → G}

theorem pow_in (hLM : L ≤ M) (h : IsCosetRepresentativeSystem L M σ) {g : G} (hgL : g ∈ Gal L) : ∃ N : ℕ, 0 < N ∧ g ^ N ∈ Gal M := by
  have hc : Fintype.card I < Fintype.card (Fin (Fintype.card I + 1)) := by simp
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card I + 1) => SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) (g ^ (t : ℕ))) hc
  have e' := (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf_eq_iff hLM h (pow_mem hgL _) (pow_mem hgL _)).1 e
  have hne : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · refine ⟨j - i, by omega, ?_⟩
    have : g ^ (j : ℕ) = g ^ (i : ℕ) * g ^ ((j : ℕ) - i) := by rw [← pow_add]; congr 1; omega
    rw [this, inv_mul_cancel_left] at e'; exact e'
  · refine ⟨i - j, by omega, ?_⟩
    have e2 := inv_mem e'
    have : g ^ (i : ℕ) = g ^ (j : ℕ) * g ^ ((i : ℕ) - j) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_inv_rev, inv_inv, inv_mul_cancel_left] at e2
    exact e2

theorem inv_mul_notMem_gal_symm (hLM : L ≤ M) (h : IsCosetRepresentativeSystem L M σ) (hg : GalOver L M) {g s s' : G} (hgL : g ∈ Gal L) (_hsL : s ∈ Gal L)
    (hs'L : s' ∈ Gal L) (hn : ∀ t : ℕ, (g ^ t * s)⁻¹ * s' ∉ Gal M) (t : ℕ) : (g ^ t * s')⁻¹ * s ∉ Gal M := by
  intro hin
  obtain ⟨N, hN, hgN⟩ := pow_in hLM h hgL
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  apply hn (N' * t)
  have e1 : s⁻¹ * g ^ t * s' ∈ Gal M := by
    have := inv_mem hin
    simpa [mul_inv_rev, mul_assoc] using this
  have e2 : s'⁻¹ * ((g ^ (N' + 1)) ^ t)⁻¹ * s' ∈ Gal M := conj_mem hg hs'L (inv_mem (pow_mem hgN t))
  have hp : (g ^ (N' + 1)) ^ t = g ^ (N' * t) * g ^ t := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have key : (g ^ (N' * t) * s)⁻¹ * s' = (s⁻¹ * g ^ t * s') * (s'⁻¹ * ((g ^ (N' + 1)) ^ t)⁻¹ * s') := by
    rw [hp]; group
  rw [key]; exact mul_mem e1 e2

omit [Fintype I] in
theorem cyc_eq (hLM : L ≤ M) (h : IsCosetRepresentativeSystem L M σ) (hg : GalOver L M) {g s : G} (hgL : g ∈ Gal L) (hsL : s ∈ Gal L)
    (t : ℕ) : SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) (g ^ t * s) =
      SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) (σ (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) g) ^ t * σ (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) s)) := by
  set gx := σ (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) g)
  set sx := σ (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf σ (Gal M) s)
  have h₁ : gx⁻¹ * g ∈ Gal M := SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf_spec h hgL
  have h₂ : sx⁻¹ * s ∈ Gal M := SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf_spec h hsL
  have gxL : gx ∈ Gal L := h.1 _
  have sxL : sx ∈ Gal L := h.1 _
  refine (SemistableCompatibility.EmbeddingIndexInjective.cosetIndexOf_eq_iff hLM h (mul_mem (pow_mem hgL t) hsL) (mul_mem (pow_mem gxL t) sxL)).2 ?_
  have k1 := pow_mod hg gxL h₁ t
  rw [mul_inv_cancel_left] at k1
  have k2 := inv_mem k1
  rw [mul_inv_rev, inv_inv] at k2
  have k3 := conj_mem hg sxL k2
  have e : (g ^ t * s)⁻¹ * (gx ^ t * sx) = (sx⁻¹ * s)⁻¹ * (sx⁻¹ * ((g ^ t)⁻¹ * gx ^ t) * sx) := by group
  rw [e]; exact mul_mem (inv_mem h₂) k3

theorem swap_one {J : Type} [DecidableEq J] (φ : J → ℤ) {A B : J} (hAB : A ≠ B) (hφ : φ A ≠ φ B) (q q' : ℕ → J)
    {o : ℕ} (ho : 0 < o) (hq : q 0 = A) (hq' : q' 0 = B) (hqB : ∀ t, q t ≠ B) (hqA : ∀ t, q' t ≠ A)
    (heq : ∑ t ∈ Finset.range o, φ (q t) = ∑ t ∈ Finset.range o, φ (q' t)) :
    ∑ t ∈ Finset.range o, φ (Equiv.swap A B (q t)) ≠ ∑ t ∈ Finset.range o, φ (Equiv.swap A B (q' t)) := by
  have nn : ∀ (r : ℕ → J) (X : J), ∀ t ∈ Finset.range o, (0 : ℤ) ≤ if r t = X then 1 else 0 := fun r X t _ => by
    split_ifs <;> norm_num
  have cA := Finset.single_le_sum (nn q A) (Finset.mem_range.2 ho)
  have cB := Finset.single_le_sum (nn q' B) (Finset.mem_range.2 ho)
  simp only [hq, hq', if_true] at cA cB
  have zB : (∑ t ∈ Finset.range o, if q t = B then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => if_neg (hqB t)
  have zA : (∑ t ∈ Finset.range o, if q' t = A then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => if_neg (hqA t)
  rw [SemistableCompatibility.MultisetWeightProduct.sum_swap φ A B hAB q o, SemistableCompatibility.MultisetWeightProduct.sum_swap φ A B hAB q' o, zB, zA, heq]
  intro h
  have h2 : (φ B - φ A) * ((∑ t ∈ Finset.range o, if q t = A then (1 : ℤ) else 0) +
      ∑ t ∈ Finset.range o, if q' t = B then (1 : ℤ) else 0) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hφ (by linarith)
  · linarith

theorem swap_sep {J : Type} [DecidableEq J] (f : J → ℤ × ℤ) {A B : J} (hAB : A ≠ B) (hf : f A ≠ f B) (q q' : ℕ → J)
    {o : ℕ} (ho : 0 < o) (hq : q 0 = A) (hq' : q' 0 = B) (hqB : ∀ t, q t ≠ B) (hqA : ∀ t, q' t ≠ A)
    (heq : ∑ t ∈ Finset.range o, f (q t) = ∑ t ∈ Finset.range o, f (q' t)) :
    ∑ t ∈ Finset.range o, f (Equiv.swap A B (q t)) ≠ ∑ t ∈ Finset.range o, f (Equiv.swap A B (q' t)) := by
  intro hs
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  have s1 := congrArg Prod.fst hs
  have s2 := congrArg Prod.snd hs
  simp only [Prod.fst_sum, Prod.snd_sum] at e1 e2 s1 s2
  by_cases h1 : (f A).1 = (f B).1
  · have h2 : (f A).2 ≠ (f B).2 := fun h2 => hf (Prod.ext h1 h2)
    exact swap_one (fun x => (f x).2) hAB h2 q q' ho hq hq' hqB hqA e2 s2
  · exact swap_one (fun x => (f x).1) hAB h1 q q' ho hq hq' hqB hqA e1 s1

theorem par_sum (x : ℕ → ℤ) (hx : ∀ t, x t = 1 ∨ x t = -1) (o : ℕ) :
    ∃ k : ℤ, ∑ t ∈ Finset.range o, x t = o - 2 * k := by
  induction o with
  | zero => exact ⟨0, by simp⟩
  | succ o ih =>
    obtain ⟨k, hk⟩ := ih
    rcases hx o with h | h
    · exact ⟨k, by rw [Finset.sum_range_succ, hk, h]; push_cast; ring⟩
    · exact ⟨k + 1, by rw [Finset.sum_range_succ, hk, h]; push_cast; ring⟩

theorem abs_sum_bd (x : ℕ → ℤ) {C : ℤ} (hx : ∀ t, |x t| ≤ C) (o : ℕ) :
    |∑ t ∈ Finset.range o, x t| ≤ o * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => hx t).trans ?_
  simp

theorem wt_ne {o m : ℕ} (v v' : ℕ → ℤ × ℤ) (u u' : ℕ → ℤ)
    (hv : ∀ t, |(v t).1| ≤ (m : ℤ) - 1 ∧ ((v t).2 = 1 ∨ (v t).2 = -1))
    (hv' : ∀ t, |(v' t).1| ≤ (m : ℤ) - 1 ∧ ((v' t).2 = 1 ∨ (v' t).2 = -1))
    (hne : ∑ t ∈ Finset.range o, v t ≠ ∑ t ∈ Finset.range o, v' t)
    (hu : ∑ t ∈ Finset.range o, u t = ∑ t ∈ Finset.range o, u' t) {a b e : ℤ} (hb : 0 < b)
    (he : b * (2 * m) * o < e) :
    ∑ t ∈ Finset.range o, (a * u t + b * (v t).1 + e * (v t).2) ≠
      ∑ t ∈ Finset.range o, (a * u' t + b * (v' t).1 + e * (v' t).2) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hu]
  intro h
  obtain ⟨k, hk⟩ := par_sum (fun t => (v t).2) (fun t => (hv t).2) o
  obtain ⟨k', hk'⟩ := par_sum (fun t => (v' t).2) (fun t => (hv' t).2) o
  have bG := abs_sum_bd (fun t => (v t).1) (fun t => (hv t).1) o
  have bG' := abs_sum_bd (fun t => (v' t).1) (fun t => (hv' t).1) o
  set G1 := ∑ t ∈ Finset.range o, (v t).1
  set G2 := ∑ t ∈ Finset.range o, (v' t).1
  rw [hk, hk'] at h
  have key : b * (G1 - G2) = 2 * e * (k - k') := by linear_combination h
  have hX : |G1 - G2| ≤ 2 * (o * ((m : ℤ) - 1)) := by
    have := abs_sub G1 G2; linarith
  have ho : (0 : ℤ) ≤ o := by positivity
  have hbX : b * |G1 - G2| ≤ b * (2 * m * o) := by
    refine mul_le_mul_of_nonneg_left (hX.trans ?_) hb.le
    nlinarith
  have he0 : 0 < e := by
    have : 0 ≤ b * (2 * m) * o := by positivity
    linarith
  by_cases hkk : k = k'
  · subst hkk
    have h0 : G1 - G2 = 0 := by
      have : b * (G1 - G2) = 0 := by rw [key]; ring
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact h1
    apply hne
    rw [Prod.ext_iff]
    simp only [Prod.fst_sum, Prod.snd_sum]
    exact ⟨by linarith, by rw [hk, hk']⟩
  · have h1 : 1 ≤ |k - k'| := Int.one_le_abs (sub_ne_zero.2 hkk)
    have h2 : |b * (G1 - G2)| = 2 * e * |k - k'| := by
      rw [key, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos he0]
    rw [abs_mul, abs_of_pos hb] at h2
    have : 2 * e ≤ 2 * e * |k - k'| := by nlinarith
    have : b * (2 * ↑m) * ↑o = b * (2 * ↑m * ↑o) := by ring
    linarith

end WeightSumAbsBound
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace ReferencePlacePositivity
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem fst_cosetIndexOf {s : G} (hs : s ∈ Gal d.L) : (cosetIndexOf (sg d) (Gal d.M) s).1 = cosetIndexOf d.σa (Gal d.K) s := by
  set x := cosetIndexOf (sg d) (Gal d.M) s
  have hx : (sg d x)⁻¹ * s ∈ Gal d.M := cosetIndexOf_spec (isCosetRepresentativeSystem_embeddingField d) hs
  symm
  refine cosetIndexOf_eq d.f1.cosetRepresentatives hs ?_
  have e : (d.σa x.1)⁻¹ * s = d.σb x.2 * ((sg d x)⁻¹ * s) := by simp only [sg, prG]; group
  rw [e]; exact mul_mem (d.r2.1 x.2) (Gal_anti d.le hx)

theorem abs_enc_fst_le_and_snd_sign (y : Fin (2 * d.m)) : |(enc d y).1| ≤ (d.m : ℤ) - 1 ∧ ((enc d y).2 = 1 ∨ (enc d y).2 = -1) := by
  have h := ((ey d) y).1.isLt
  refine ⟨?_, ?_⟩
  · simp only [enc]; rw [abs_le]; constructor <;> omega
  · simp only [enc]; split_ifs <;> simp

theorem base_bd (r : Qb →+* Ql p) (x : TowerCosetIndex d) :
    |(base d r x).1| ≤ (d.m : ℤ) - 1 ∧ ((base d r x).2 = 1 ∨ (base d r x).2 = -1) := by
  unfold base; split_ifs
  · have := abs_enc_fst_le_and_snd_sign d x.2
    exact ⟨this.1, by rcases this.2 with h | h <;> simp [h]⟩
  · exact abs_enc_fst_le_and_snd_sign d x.2

theorem abs_labT_fst_le_and_snd_sign (r : Qb →+* Ql p) (T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d) (x : TowerCosetIndex d) :
    |(tripleEmbeddingLabel₂ d r T x).1| ≤ (d.m : ℤ) - 1 ∧ ((tripleEmbeddingLabel₂ d r T x).2 = 1 ∨ (tripleEmbeddingLabel₂ d r T x).2 = -1) := by
  unfold tripleEmbeddingLabel₂; split_ifs <;> exact base_bd d r _

theorem encoding_injective {y y' : Fin (2 * d.m)} (h : enc d y = enc d y') : y = y' := by
  apply (ey d).injective
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [enc] at h1 h2
  apply Prod.ext
  · apply Fin.ext; omega
  · revert h2
    generalize (ey d y).2 = u
    generalize (ey d y').2 = u'
    intro h2
    fin_cases u <;> fin_cases u' <;> simp_all

theorem base_inj (r : Qb →+* Ql p) {x y : TowerCosetIndex d} (h1 : x.1 = y.1) (hne : x ≠ y) : base d r x ≠ base d r y := by
  intro h
  apply hne; apply Prod.ext h1
  apply encoding_injective d
  unfold base at h; split_ifs at h
  · exact Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)
  · exact h

theorem posE_ejx {P : Ideal Zb} (hP : isPositivePlaceOverP d P) (t : Fin (kk d)) : isOverPositivePlace d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) := by
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hP.1 hP.2.1
  unfold isOverPositivePlace
  rw [idealOfEmbedding_eq (numberedEmbedding_induces₂ d hR.1 hR.2 t)]
  obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L P
  have h0 : liesOverChosenPlace d.L P := hP.2.2
  rw [e] at h0
  exact (liesOverChosenPlace_smul_of_mem_gal d.f0.fdL.1 hg).1 h0

theorem isPositivePlaceOverP_ex : ∃ P, isPositivePlaceOverP d P := by
  by_cases h : isOverPositivePlace d (SemistableCompatibility.ConjugateEmbeddingLabel.basePadicEmbedding (p := p))
  · exact ⟨idealOfEmbedding SemistableCompatibility.ConjugateEmbeddingLabel.basePadicEmbedding, (idealOfEmbedding_isMaximal_and_mem _).1, (idealOfEmbedding_isMaximal_and_mem _).2, h⟩
  · exact ⟨idealOfEmbedding ((SemistableCompatibility.ConjugateEmbeddingLabel.basePadicEmbedding (p := p)).comp (ComplexConjugationSwap.cj : Qb →+* Qb)), (idealOfEmbedding_isMaximal_and_mem _).1, (idealOfEmbedding_isMaximal_and_mem _).2,
      (ComplexConjugationSwap.isOverPositivePlace_comp_complexConj d _).2 h⟩

end ReferencePlacePositivity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace LabelLocalitySeparation
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily

theorem labelSeparation_holds : LabelSeparation := by
  intro p _ d a b e hb he g hg s hs s' hs' hss hn
  obtain ⟨P₀, hP₀⟩ := ReferencePlacePositivity.isPositivePlaceOverP_ex d
  set T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d :=
    (cosetIndexOf (sg d) (Gal d.M) g, cosetIndexOf (sg d) (Gal d.M) s, cosetIndexOf (sg d) (Gal d.M) s') with hT
  set j := numberedEmbedding₂ d (orbitRepIdeal d.L P₀) (tpos d T) with hj
  have htrp : isEmbeddingOfTriple d j T := ⟨P₀, hP₀, rfl⟩
  have hsp : isSpecialEmbedding₂ d j := ⟨P₀, hP₀, tpos d T, rfl⟩
  have hpos : isOverPositivePlace d j := ReferencePlacePositivity.posE_ejx d hP₀ _
  have hvv : ∀ x ∈ Gal d.L, vv d (j.comp (x : Qb →+* Qb)) = tripleEmbeddingLabel₂ d j T (cosetIndexOf (sg d) (Gal d.M) x) := fun x hx => by
    unfold vv; rw [if_pos ((ComplexConjugationSwap.isOverPositivePlace_comp d j hx).2 hpos), ComplexConjugationSwap.vpos_comp_eq_lab_of_spcl d hsp hx, ComplexConjugationSwap.lab_eq_labT_of_trp d htrp]
  have huu : ∀ x ∈ Gal d.L, uu d (j.comp (x : Qb →+* Qb)) = upos d (j.comp (x : Qb →+* Qb)) := fun x hx => by
    unfold uu; rw [if_pos ((ComplexConjugationSwap.isOverPositivePlace_comp d j hx).2 hpos)]
  have hgt : ∀ t : ℕ, g ^ t * s ∈ Gal d.L := fun t => mul_mem (pow_mem hg t) hs
  have hgt' : ∀ t : ℕ, g ^ t * s' ∈ Gal d.L := fun t => mul_mem (pow_mem hg t) hs'
  have hu : ∀ t : ℕ, upos d (j.comp ((g ^ t * s' : G) : Qb →+* Qb)) = upos d (j.comp ((g ^ t * s : G) : Qb →+* Qb)) :=
    fun t => by
      have e1 : g ^ t * s' = (g ^ t * s) * (s⁻¹ * s') := by group
      rw [e1, ← comp_mul, ComplexConjugationSwap.upos_comp_of_mem_gal_K d _ hss]
  have hLM := PlaceEmbeddingFamily.hLM d
  have cosetRepresentatives := PlaceEmbeddingFamily.isCosetRepresentativeSystem_embeddingField d
  have gal := d.f0.gal
  have hq : ∀ F : TowerCosetIndex d → ℤ × ℤ, ∀ x ∈ Gal d.L, cyclicOrbitSum d F T.1 (cosetIndexOf (sg d) (Gal d.M) x) =
      ∑ t ∈ Finset.range (d.c * (2 * d.m)), F (cosetIndexOf (sg d) (Gal d.M) (g ^ t * x)) := fun F x hx => by
    unfold cyclicOrbitSum relativeDegree₂
    exact Finset.sum_congr rfl fun t _ => by rw [WeightSumAbsBound.cyc_eq hLM cosetRepresentatives gal hg hx t]
  have hfst : T.2.1.1 = T.2.2.1 := by
    show (cosetIndexOf (sg d) (Gal d.M) s).1 = (cosetIndexOf (sg d) (Gal d.M) s').1
    rw [ReferencePlacePositivity.fst_cosetIndexOf d hs, ReferencePlacePositivity.fst_cosetIndexOf d hs']
    exact (cosetIndexOf_eq_iff (PlaceEmbeddingFamily.hLK d) d.f1.cosetRepresentatives hs hs').2 hss
  have hAB : T.2.1 ≠ T.2.2 := fun h => hn 0 (by simpa using (cosetIndexOf_eq_iff hLM cosetRepresentatives hs hs').1 h)
  have hqB : ∀ t : ℕ, cosetIndexOf (sg d) (Gal d.M) (g ^ t * s) ≠ T.2.2 := fun t h =>
    hn t ((cosetIndexOf_eq_iff hLM cosetRepresentatives (hgt t) hs').1 h)
  have hqA : ∀ t : ℕ, cosetIndexOf (sg d) (Gal d.M) (g ^ t * s') ≠ T.2.1 := fun t h =>
    WeightSumAbsBound.inv_mul_notMem_gal_symm hLM cosetRepresentatives gal hg hs hs' hn t ((cosetIndexOf_eq_iff hLM cosetRepresentatives (hgt' t) hs).1 h)
  have hq0 : cosetIndexOf (sg d) (Gal d.M) (g ^ 0 * s) = T.2.1 := by
    show cosetIndexOf (sg d) (Gal d.M) (g ^ 0 * s) = cosetIndexOf (sg d) (Gal d.M) s; rw [pow_zero, one_mul]
  have hq0' : cosetIndexOf (sg d) (Gal d.M) (g ^ 0 * s') = T.2.2 := by
    show cosetIndexOf (sg d) (Gal d.M) (g ^ 0 * s') = cosetIndexOf (sg d) (Gal d.M) s'; rw [pow_zero, one_mul]
  have ho : 0 < d.c * (2 * d.m) := by have := d.hc; have := d.hm; positivity
  have hne : ∑ t ∈ Finset.range (d.c * (2 * d.m)), tripleEmbeddingLabel₂ d j T (cosetIndexOf (sg d) (Gal d.M) (g ^ t * s)) ≠
      ∑ t ∈ Finset.range (d.c * (2 * d.m)), tripleEmbeddingLabel₂ d j T (cosetIndexOf (sg d) (Gal d.M) (g ^ t * s')) := by
    by_cases hc : cyclicOrbitSum d (base d j) T.1 T.2.1 = cyclicOrbitSum d (base d j) T.1 T.2.2
    · have hl : tripleEmbeddingLabel₂ d j T = fun x => base d j (Equiv.swap T.2.1 T.2.2 x) := by
        funext x; unfold tripleEmbeddingLabel₂; rw [if_pos ⟨hfst, hc⟩]
      rw [hl]
      have hc' := (hq (base d j) s hs).symm.trans (hc.trans (hq (base d j) s' hs'))
      exact WeightSumAbsBound.swap_sep (base d j) hAB (ReferencePlacePositivity.base_inj d j hfst hAB)
        (fun t => cosetIndexOf (sg d) (Gal d.M) (g ^ t * s)) (fun t => cosetIndexOf (sg d) (Gal d.M) (g ^ t * s')) ho hq0 hq0'
        hqB hqA hc'
    · have hl : tripleEmbeddingLabel₂ d j T = base d j := by
        funext x; unfold tripleEmbeddingLabel₂; rw [if_neg (fun h => hc h.2)]
      rw [hl]
      intro h
      exact hc ((hq (base d j) s hs).trans (h.trans (hq (base d j) s' hs').symm))
  have key := WeightSumAbsBound.wt_ne (o := d.c * (2 * d.m)) (m := d.m)
    (fun t => tripleEmbeddingLabel₂ d j T (cosetIndexOf (sg d) (Gal d.M) (g ^ t * s)))
    (fun t => tripleEmbeddingLabel₂ d j T (cosetIndexOf (sg d) (Gal d.M) (g ^ t * s')))
    (fun t => upos d (j.comp ((g ^ t * s : G) : Qb →+* Qb)))
    (fun t => upos d (j.comp ((g ^ t * s' : G) : Qb →+* Qb)))
    (fun t => ReferencePlacePositivity.abs_labT_fst_le_and_snd_sign d j T _) (fun t => ReferencePlacePositivity.abs_labT_fst_le_and_snd_sign d j T _) hne
    (Finset.sum_congr rfl fun t _ => (hu t).symm) (a := a) hb he
  refine ⟨j, ?_⟩
  convert key using 2
  · next t _ => simp only [huu _ (hgt t), hvv _ (hgt t)]
  · next t _ => simp only [huu _ (hgt' t), hvv _ (hgt' t)]

end LabelLocalitySeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem FieldEnlargementLabel.fieldEnlargementLabel_holds : FieldEnlargementLabel.EmbeddingLabelsGiveWeights := FieldEnlargementLabel.embeddingLabelsGiveWeights_of LabelLocalitySeparation.labelWeightLocality_holds LabelLocalitySeparation.labelSeparation_holds

theorem DeRhamFieldsAndCharacters.existsFieldsAndWeights_of_manyEmbeddings (hE : FieldEnlargementLabel.ExistsFieldsWithManyEmbeddings) : DeRhamFieldsAndCharacters.ExistsFieldsAndWeights₂ := DeRhamFieldsAndCharacters.existsFieldsAndWeights_of_labels hE FieldEnlargementLabel.fieldEnlargementLabel_holds

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW StBase)
open RegularReciprocity (W0)
namespace InducedPairPreparationWeightBound

variable {p n : ℕ} [Fact p.Prime]

theorem mv_comp {c c₂ : ℕ} {M₁ M : Fld} {a b b' : Fin c → G} {d e e' : Fin c₂ → G} (h : RepresentativesMovedUp M₁ M a b d e)
    (h' : RepresentativesMovedUp M₁ M b b' e e') : RepresentativesMovedUp M₁ M a b' d e' :=
  ⟨fun i => by simpa [mul_assoc] using mul_mem (h.1 i) (h'.1 i),
    fun x => by simpa [mul_assoc] using mul_mem (h.2 x) (h'.2 x)⟩

theorem mv_mono {c c₂ : ℕ} {A₁ A B₁ B : Fld} {a b : Fin c → G} {d e : Fin c₂ → G} (h : RepresentativesMovedUp A₁ A a b d e)
    (h₁ : B₁ ≤ A₁) (h₂ : B ≤ A) : RepresentativesMovedUp B₁ B a b d e :=
  ⟨fun i => WeightSpread.gal_anti h₁ (h.1 i), fun x => WeightSpread.gal_anti h₂ (h.2 x)⟩

theorem frame_congr {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n} {L A₁ A B₁ B : Fld}
    {σ₁ : Fin D.c → G} {σ₂ : Fin (2 * (D.c * D.rk)) → G} (h₁ : A₁ = B₁) (h : A = B) [NumberField A₁] [NumberField A]
    [NumberField B₁] [NumberField B] (hf : Frame ι K Y r D L A₁ A σ₁ σ₂) : Frame ι K Y r D L B₁ B σ₁ σ₂ := by
  subst h₁ h; exact hf

theorem upto_ex (i : In) (fu : FrUp) {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n} {M₁ M L₂ : Fld}
    [NumberField M₁] [NumberField M] [NumberField (M₁ ⊔ L₂ : Fld)] [NumberField (M ⊔ L₂ : Fld)] {σ₁ σ₁₂ : Fin D.c → G}
    {σ₂ σ₂₂ : Fin (2 * (D.c * D.rk)) → G} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y)
    (hmv : RepresentativesMovedUp M₁ M σ₁ σ₁₂ σ₂ σ₂₂) (fr₂ : Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂) (Y' : Fld)
    (hY' : FiniteDimensional ℚ Y') :
    ∃ Yp : Fld, IsAvoidField L₂ Yp ∧ Y' ≤ Yp ∧ DeRhamInducedPairPreparation.UpTo ι K Y r D M₁ M L₂ Yp σ₁ σ₂ := by
  have kit := i.old.sharedTransfer.avoidFieldsTransfer
  obtain ⟨Z, hZ, -, -, hup⟩ := fu p n ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂ hr hY fr₂
  have : FiniteDimensional ℚ Z := hZ.fin
  obtain ⟨Yp, hYp, hle⟩ := kit.1 L₂ (Z ⊔ Y') fr₂.fl1.fdL inferInstance
  refine ⟨Yp, hYp, le_sup_right.trans hle, fun Y'' L₃ i1 i2 hY'' hext => ?_⟩
  have hL : L₂ ≤ L₃ := kit.2.2.2.1 _ _ _ hext
  have heq₁ : M₁ ⊔ L₂ ⊔ L₃ = M₁ ⊔ L₃ := by rw [sup_assoc, sup_eq_right.2 hL]
  have heq : M ⊔ L₂ ⊔ L₃ = M ⊔ L₃ := by rw [sup_assoc, sup_eq_right.2 hL]
  have : NumberField (M₁ ⊔ L₂ ⊔ L₃ : Fld) := heq₁ ▸ i1
  have : NumberField (M ⊔ L₂ ⊔ L₃ : Fld) := heq ▸ i2
  obtain ⟨σ₁₃, σ₂₃, hs, hf⟩ := hup Y'' L₃ ((le_sup_left.trans hle).trans hY'') hext
  exact ⟨σ₁₃, σ₂₃, mv_comp hmv (mv_mono hs le_sup_left le_sup_left), frame_congr heq₁ heq hf⟩

theorem mu_bd (i : In) (ι : Ql p ≃+* ℂ) {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hr : DeRhamRepHypotheses K Y μ r) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ μ j, |x| ≤ C := by
  have hK : FiniteDimensional ℚ K := hr.fd.1.fd
  let _ : NumberField K := CharactersWithLocalConditions.nf K
  obtain ⟨C, hC⟩ := ((i.drL p ι K hr.fd).1 n r μ hr.rep hr.dr).2.2.2.2.2.2.1
  exact ⟨max C 0, le_max_right _ _, fun j x hx => (hC j x hx).trans (le_max_left _ _)⟩

end InducedPairPreparationWeightBound
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW StBase)
open RegularReciprocity (W0)
namespace DeRhamOneStepFields
open DeRhamInducedPairSetup

theorem inducedPairFieldsExist_holds₂ : DeRhamInducedPairSetup.InducedPairFieldsExist := by
  intro i fu xl p n hp ι K Y Y' μ r D L M₁ M hM₁ hM σ₁ σ₂ κ J hJ e τ hr fr av ht
  have kit := i.old.sharedTransfer.avoidFieldsTransfer
  obtain ⟨Cμ, hCμ0, hCμ⟩ := InducedPairPreparationWeightBound.mu_bd i ι hr
  have hK : FiniteDimensional ℚ K := hr.fd.1.fd
  let _ : NumberField K := CharactersWithLocalConditions.nf K
  have hKM : K ≤ M := kit.2.2.2.1 _ _ _ fr.extM
  have drM : DrW M μ r := (((i.drL p ι K hr.fd).1 n r μ hr.rep hr.dr).1 M hKM fr.fl2.fdM).1
  let e' : Option J → ℕ := fun o => Option.elim o n e
  let τ' : ∀ o, Rep (e' o) (Ol p) := fun o => match o with
    | none => r
    | some l => τ l
  have hτ' : ∀ o, IsRep (Gal M) (τ' o) ∧ AutomorphyLifting.UnrAe M (τ' o) ∧ ∃ ν, DrW M ν (τ' o) := by
    rintro (_ | l)
    · exact ⟨WeightSpread.rep_mono hKM hr.rep, WeightSpread.unr_mono hKM hr.unr, μ, drM⟩
    · exact ht l
  obtain ⟨L₁, hN11, hN1, σ₁₁, σ₂₁, d, X, u, ν, e₁, mv₁, fr₁, hd, xp⟩ :=
    xl p n ι K Y Y' r D L M₁ M σ₁ σ₂ (|κ| + 2 * Cμ) (Option J) e' τ' hr.rep hr.fin fr av hτ'
  subst hd
  have fdL1 : FiniteDimensional ℚ L₁ := fr₁.fl1.fdL.1.fd
  let iL1 : NumberField L₁ := CharactersWithLocalConditions.nf L₁
  have fdM11 : FiniteDimensional ℚ (M₁ ⊔ L₁ : Fld) := NumberField.to_finiteDimensional
  have hle1 : (M₁ ⊔ L₁ : Fld) ≤ M ⊔ L₁ := sup_le_sup_right fr.le L₁
  have hKL1 : K ≤ L₁ := kit.2.2.2.1 _ _ _ fr₁.extL
  have hrM1 : IsRep (Gal (M ⊔ L₁)) r := WeightSpread.rep_mono (hKL1.trans le_sup_right) hr.rep
  obtain ⟨α, ha⟩ := xp.aut
  have repX : IsRep (Gal (M₁ ⊔ L₁)) X := ha.att.1
  have repX' : IsRep (Gal (M ⊔ L₁)) X := WeightSpread.rep_mono hle1 repX
  have htn := (i.old.sharedTransfer.auxiliaryHypothesis₃ p n _ (M ⊔ L₁) r r X fr₁.fl2.fdM hrM1 hrM1 repX').1
  let eN : Fin (nN D) ≃ DeRhamInducedPairPreparation.InductionIndex D × Fin D.rk :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
  have hcard : Fintype.card (∀ t : Fin (D.s + 1), Fin (curveFirstExponents n D.k t + 1)) = D.rk := by
    rw [WeightGapSeparation.card_pi_curveFirstExponents n D.s D.k (by have := hr.one; omega)]; rfl
  let eZ : Fin D.rk ≃ ∀ t : Fin (D.s + 1), Fin (curveFirstExponents n D.k t + 1) := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨ρ₀, hρ₀, hρr⟩ := (i.old.indL i.old.sharedTransfer.win.basic i.old.sharedTransfer.win.hodge i.old.sharedTransfer.brG i.old.sharedTransfer.relT p
    (nN D) D.rk L₁ (M ⊔ L₁) (DeRhamInducedPairPreparation.InductionIndex D) (prG σ₁₁ σ₂₁) D.B₀ eN (tn r X) fr₁.fl2 htn).1
  have hYb : ∀ t, IsRep (Gal (M₁ ⊔ L₁)) (D.Yb t) := fun t => by
    obtain ⟨π, hπ⟩ := (fr₁.blk t).2
    exact hπ.aut.att.1
  obtain ⟨⟨Z₀, hZ₀, hZr, -, -, -⟩, -⟩ := i.old.repC p (D.s + 1) D.rk (D.c * D.rk) D.c L₁ (M₁ ⊔ L₁) (Fin D.c) σ₁₁
    (fun _ => 1) D.Yb (curveFirstExponents n D.k) eZ finProdFinEquiv.symm σ₁₁ fdL1 le_sup_right fdM11 fr₁.fl1.cosetRepresentatives
    (PolarisedDeformation.hi.isRep_one _) hYb
  obtain ⟨B₀, hB₀, hBr⟩ := (i.old.indL i.old.sharedTransfer.win.basic i.old.sharedTransfer.win.hodge i.old.sharedTransfer.brG i.old.sharedTransfer.relT p
    (nN D) D.rk L₁ (M ⊔ L₁) (DeRhamInducedPairPreparation.InductionIndex D) (prG σ₁₁ σ₂₁) D.B₀ eN Z₀ fr₁.fl2 (WeightSpread.rep_mono hle1 hZr)).1
  obtain ⟨Mk₁, hMk₁, k₁⟩ := kit.2.2.2.2.2.2.2.2.1 p _ L₁ ρ₀ fr₁.fl1.fdL hρr
  obtain ⟨Mk₂, hMk₂, k₂⟩ := kit.2.2.2.2.2.2.2.2.1 p _ L₁ B₀ fr₁.fl1.fdL hBr
  have : FiniteDimensional ℚ Mk₁ := hMk₁.fin
  have : FiniteDimensional ℚ Mk₂ := hMk₂.fin
  obtain ⟨Mr, hMr, hMle⟩ := kit.1 L₁ (Mk₁ ⊔ Mk₂) fr₁.fl1.fdL inferInstance
  obtain ⟨Z₁, hZ₁, -, -, hup1⟩ := fu p n ι K Y r D L₁ (M₁ ⊔ L₁) (M ⊔ L₁) σ₁₁ σ₂₁ hr.rep hr.fin fr₁
  have : FiniteDimensional ℚ Z₁ := hZ₁.fin
  have : FiniteDimensional ℚ Y' := av.fin
  obtain ⟨Ys, hYs, hYsle⟩ := kit.1 L₁ (Z₁ ⊔ Y') fr₁.fl1.fdL inferInstance
  obtain ⟨Cν, hCν0, hCν⟩ := WeightGapSeparation.abs_bd ν
  obtain ⟨Cz, hCz0, hCz⟩ := WeightGapSeparation.exists_bound_inducedPair_weights D
  obtain ⟨m, L₂, hN2, α₂, A, νA, hm, ext12, sda, gap, absb⟩ := i.old.seed p ι L₁ Mr Ys
    (2 * nN D + 1 + (n * dX D + 1) + ∑ l, (e l * dX D + 1)) (|κ| + 2 * Cν + 2 * Cμ + 2 * Cz + 1)
    (fun m => AutomorphyLifting.E.hf (nN D * m) - deRhamExponentSum D) fr₁.fl1.fdL fr₁.fl1.mu hMr hYs
  have le₂ : L₁ ≤ L₂ := kit.2.2.2.1 _ _ _ ext12
  have e₂ : Ext L L₂ Y' := kit.2.1 L L₁ L₂ Y' Ys e₁ ext12 (le_sup_right.trans hYsle)
  have fd₂ : FiniteDimensional ℚ L₂ := ext12.fd.1.fd
  have hN3 : NumberField (M ⊔ L₂ : Fld) := WeightSpread.nf_sup M L₂ fd₂
  have hN31 : NumberField (M₁ ⊔ L₂ : Fld) := WeightSpread.nf_sup M₁ L₂ fd₂
  have heq : M ⊔ L₁ ⊔ L₂ = M ⊔ L₂ := by rw [sup_assoc, sup_eq_right.2 le₂]
  have heq₁ : M₁ ⊔ L₁ ⊔ L₂ = M₁ ⊔ L₂ := by rw [sup_assoc, sup_eq_right.2 le₂]
  have : NumberField (M ⊔ L₁ ⊔ L₂ : Fld) := heq ▸ hN3
  have : NumberField (M₁ ⊔ L₁ ⊔ L₂ : Fld) := heq₁ ▸ hN31
  obtain ⟨σ₁₂, σ₂₂, mv₂', fr₂'⟩ := hup1 Ys L₂ (le_sup_left.trans hYsle) ext12
  have fr₂ : Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂ := InducedPairPreparationWeightBound.frame_congr heq₁ heq fr₂'
  have mv₂ : RepresentativesMovedUp M₁ M σ₁₁ σ₁₂ σ₂₁ σ₂₂ := InducedPairPreparationWeightBound.mv_mono mv₂' le_sup_left le_sup_left
  have mv : RepresentativesMovedUp M₁ M σ₁ σ₁₂ σ₂ σ₂₂ := InducedPairPreparationWeightBound.mv_comp mv₁ mv₂
  obtain ⟨Yp, hYp, hY'p, hupto⟩ := InducedPairPreparationWeightBound.upto_ex i fu hr.rep hr.fin mv fr₂ Y' av.fin
  have hsum : ∀ l, e l * dX D + 1 ≤ ∑ l, (e l * dX D + 1) := fun l =>
    Finset.single_le_sum (f := fun l => e l * dX D + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have mb : 2 * nN D + 1 < m ∧ n * dX D + 1 < m ∧ ∀ l, e l * dX D + 1 < m :=
    ⟨by omega, by omega, fun l => by have := hsum l; omega⟩
  have nodZ : ∀ j, (muZ D 0 0 0 j).Nodup := fun j => by
    unfold muZ; rw [WeightGapSeparation.wTh_zero]; exact fr.nod j
  have gA : Gap κ fun j => multisetSumset ν (νA j) := fun j =>
    WeightGapSeparation.gap_sum (fun a ha a' ha' hne => by have := xp.gap j a ha a' ha' hne; linarith [le_abs_self κ])
      hCν (fun b hb b' hb' hne => by have := gap j b hb b' hb' hne; linarith [le_abs_self κ])
  have nA : ∀ j, (multisetSumset ν (νA j)).Nodup := fun j =>
    WeightGapSeparation.nodup_sumM_of_separated ((ha.reg j).1) ((sda.aut.reg j).1) hCν
      (fun b hb b' hb' hne => by have := gap j b hb b' hb' hne; linarith [abs_nonneg κ])
  have nS : ∀ j j', (multisetSumset (multisetSumset (μ j) ν) (νA j')).Nodup ∧ (multisetSumset (muZ D 0 0 0 j) (νA j')).Nodup := fun j j' =>
    ⟨WeightGapSeparation.nodup_sumM_of_separated (WeightGapSeparation.nodup_sumM_of_separated ((hr.reg j).1) ((ha.reg j).1) (hCμ j)
        (fun b hb b' hb' hne => by have := xp.gap j b hb b' hb' hne; linarith [abs_nonneg κ]))
      ((sda.aut.reg j').1) (WeightGapSeparation.abs_le_of_mem_sumset (hCμ j) hCν)
      (fun b hb b' hb' hne => by have := gap j' b hb b' hb' hne; linarith [abs_nonneg κ]),
     WeightGapSeparation.nodup_sumM_of_separated (nodZ j) ((sda.aut.reg j').1) (hCz j)
      (fun b hb b' hb' hne => by have := gap j' b hb b' hb' hne; linarith [abs_nonneg κ])⟩
  refine ⟨⟨L₁, σ₁₁, σ₂₁, L₂, σ₁₂, σ₂₂, X, u, ν, |κ| + 2 * Cμ, m, A, νA, Yp, Mr, eZ, eN, Z₀, ρ₀, B₀⟩, iL1, hN11, hN1,
    hN2, hN31, hN3, ?_, hupto⟩
  exact {
    inn := i, fu := fu, hr := hr, fr := fr, av := av, ht := ht, e₁ := e₁, mv₁ := mv₁, fr₁ := fr₁
    xp := ⟨⟨α, ha⟩, xp.dr, xp.str, xp.gap, xp.jw, fun l => xp.free (some l)⟩
    repX := repX, rX := ha.reg, freeR := xp.free none
    κ₁ := by linarith [le_abs_self κ]
    Z₀ := ⟨hZ₀, hZr⟩, ρ₀ := ⟨hρ₀, hρr⟩, B₀ := ⟨hB₀, hBr⟩
    mr := ⟨hMr, fun g hg => ⟨k₁ g (WeightSpread.gal_anti (le_sup_left.trans hMle) hg),
      k₂ g (WeightSpread.gal_anti (le_sup_right.trans hMle) hg)⟩⟩
    e₂ := e₂, le₂ := le₂, fd₂ := fd₂, mv := mv, mv₂ := mv₂, fr₂ := fr₂, mb := mb, sd := ⟨α₂, sda⟩
    gA := gA, nA := nA, nS := nS, ab := absb, cA := fun j => (sda.aut.reg j).2, yp := ⟨hYp, hY'p⟩ }

end DeRhamOneStepFields
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamOneStepAssembly

theorem oneOf_of (h1 : DeRhamInducedPairPreparation.OneFillerPreparation) (h2 : DeRhamInducedPairPreparation.FillerAutomorphicFree) (h3 : DeRhamInducedPairPreparation.DeRhamAuxiliaryFormFromTensorForm) : OneOf :=
  DeRhamOneFillerReduction.one_of h1 (DeRhamFillerFrameAssembly.oneFillerConclusion_of_parts h2 h3)

theorem conclusion_of_preparation_beta (h1 : DeRhamInducedPairPreparation.OneFillerPreparation) (h3 : DeRhamInducedPairPreparation.DeRhamAuxiliaryFormFromTensorForm) : OneOf :=
  oneOf_of h1 DeRhamFillerAutomorphy.fillerAutomorphicFree_holds h3

end DeRhamOneStepAssembly
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
