import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.JordanTypeAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.WeightMultisets
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace FieldEnlargementLabel
namespace UniformEmbeddingField
open SemistableCompatibility.RootExistence₂

theorem exists_field_many_embeddings_all_places (p m : ℕ) [Fact p.Prime] : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ P : Ideal Zb, P.IsMaximal →
    (p : Zb) ∈ P → ∀ K' : Fld, FiniteDimensional ℚ K' → loc K' P ≤ Gal N →
    ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧ m ≤ S.card ∧
      ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal K', j' = j.comp (g : Qb →+* Qb) → j' = j := by
  classical
  obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes (max m 2)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hq.pos
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  obtain ⟨N, fdN, hKN, stab, -⟩ := CMBaseChange.exists_normalClosure_rat (IntermediateField.adjoin ℚ {α})
  have αN : α ∈ N := hKN (IntermediateField.mem_adjoin_simple_self ℚ α)
  refine ⟨N, fdN, fun P hP hp K' _ hloc => ?_⟩
  obtain ⟨j₀, hj₀⟩ := (PadicHodge.trans p).ex P hP hp
  have hβ : j₀ α ^ q = (p : Ql p) := by rw [← map_pow, hα, map_natCast]
  obtain ⟨s, hs, hsγ⟩ := roots_ex p q hq (j₀ α) hβ
  choose! γ hγ using hsγ
  let J : Ql p → (Qb →+* Ql p) := fun x => j₀.comp (PadicHodge.res j₀ (γ x) : Qb →+* Qb)
  have hJ : ∀ x y, J x y = γ x (j₀ y) := fun x y => PadicHodge.res_spec j₀ (γ x) y
  have hJα : ∀ x ∈ s, J x α = x := fun x hx => (hJ x α).trans (hγ x hx)
  have hrange := (PadicHodge.trans p).range P j₀ hj₀
  refine ⟨s.image J, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hj
    intro y
    rw [hJ, PadicHodge.norm_gal]
    exact hj₀ y
  · rw [Finset.card_image_of_injOn fun x hx y hy e => by
      rw [← hJα x hx, ← hJα y hy, e], hs]
    omega
  · intro j hj j' hj' g hg e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj'
    have hg' : g = (PadicHodge.res j₀ (γ x))⁻¹ * PadicHodge.res j₀ (γ y) := by
      ext z
      have h1 : PadicHodge.res j₀ (γ y) z = PadicHodge.res j₀ (γ x) (g z) :=
        j₀.injective (congrArg (fun f : Qb →+* Ql p => f z) e)
      rw [AlgEquiv.mul_apply, h1]
      exact ((PadicHodge.res j₀ (γ x)).symm_apply_apply (g z)).symm
    have gD : g ∈ Dec P := by
      rw [hg', ← hrange]
      exact mul_mem (inv_mem ⟨_, rfl⟩) ⟨_, rfl⟩
    have gN : g ∈ Gal N := hloc ⟨gD, hg⟩
    have : y = x := by
      rw [← hJα y hy, ← hJα x hx, e]
      change J x (g α) = J x α
      rw [mem_Gal.1 gN α αN]
    rw [this]

end UniformEmbeddingField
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
open SemistableCompatibility (WeightsSeparateCycles)
namespace FieldEnlargementLabel

def HasManyNonconjugateEmbeddings (p : ℕ) [Fact p.Prime] (L : Fld) (k : ℕ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧ k ≤ S.card ∧
    ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal L, j' = j.comp (g : Qb →+* Qb) → j' = j

def ExistsFieldsWithManyEmbeddings : Prop := CharacterPowerConstruction.Hyp → ∀ (p c m : ℕ) [Fact p.Prime] (L M₁ Y : Fld) (σ₁ : Fin c → G) (B₀ : Finset ℕ), 0 < m →
  SplitFieldPair p L M₁ σ₁ B₀ → IsAvoidField L Y → M₁ ≤ Y →
  ∃ (L₀ M₀ : Fld) (_ : NumberField M₀) (σa : Fin c → G) (σb : Fin (2 * m) → G),
    DeRhamFieldsAndCharacters.CharacterFieldConditions p L M₁ Y σ₁ B₀ L₀ M₀ σa σb ∧ HasManyNonconjugateEmbeddings p L₀ ((c * (2 * m)) ^ 3 + 2)

def EmbeddingLabelsGiveWeights : Prop := ∀ (p c m : ℕ) [Fact p.Prime] (M₁ L₀ M₀ : Fld) (σa : Fin c → G) (σb : Fin (2 * m) → G)
  (B₀ : Finset ℕ), 0 < m → SplitFieldPair p L₀ (M₁ ⊔ L₀) σa B₀ → IsCosetRepresentativeSystem (M₁ ⊔ L₀) M₀ σb → SplitFieldPair p L₀ M₀ (prG σa σb) B₀ →
  M₁ ⊔ L₀ ≤ M₀ → HasManyNonconjugateEmbeddings p L₀ ((c * (2 * m)) ^ 3 + 2) →
  ∃ bu bg bd : (Qb →+* Ql p) → ℤ, BasicCharacterWeights L₀ (M₁ ⊔ L₀) M₀ σa σb m bu bg bd

end FieldEnlargementLabel
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace FieldEnlargementLabel
namespace CompositumChainGalois

theorem cyclotomicChar_mul (p : ℕ) [Fact p.Prime] (a b : G) : eps p (a * b) = eps p a * eps p b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem mul_mem_cyclotomicTowerGroup {p : ℕ} [Fact p.Prime] {A B : Fld} (hBA : Gal B ≤ Gal A) {a b : G} (ha : a ∈ CyclotomicTowerGalois p A)
    (hb : b ∈ CyclotomicTowerGalois p B) : a * b ∈ CyclotomicTowerGalois p A :=
  ⟨mul_mem ha.1 (hBA hb.1), by rw [cyclotomicChar_mul, ha.2, hb.2, one_mul]⟩

theorem cosetReps_comp {a b : ℕ} {A B C : Fld} {σ : Fin a → G} {τ : Fin b → G} (h1 : IsCosetRepresentativeSystem A B σ) (h2 : IsCosetRepresentativeSystem B C τ)
    (hBA : Gal B ≤ Gal A) (hCB : Gal C ≤ Gal B) : IsCosetRepresentativeSystem A C (prG σ τ) := by
  refine ⟨fun x => mul_mem (h1.1 x.1) (hBA (h2.1 x.2)), fun g hg => ?_⟩
  obtain ⟨i, hi, hu⟩ := h1.2 g hg
  obtain ⟨j, hj, hv⟩ := h2.2 _ hi
  refine ⟨(i, j), ?_, ?_⟩
  · show (σ i * τ j)⁻¹ * g ∈ Gal C
    rw [mul_inv_rev, mul_assoc]
    exact hj
  · rintro ⟨i', j'⟩ h
    change (σ i' * τ j')⁻¹ * g ∈ Gal C at h
    have hi' : (σ i')⁻¹ * g ∈ Gal B := by
      have e : (σ i')⁻¹ * g = τ j' * ((σ i' * τ j')⁻¹ * g) := by group
      rw [e]
      exact mul_mem (h2.1 j') (hCB h)
    have ei := hu i' hi'
    subst ei
    rw [mul_inv_rev, mul_assoc] at h
    have ej := hv j' h
    subst ej
    rfl

theorem galOver_sup_of_galOver {k A B : Fld} (hA : GalOver k A) (hB : GalOver k B) : GalOver k (A ⊔ B) :=
  ⟨hA.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨hA.2 g hg h (mem_Gal_sup.1 hh).1, hB.2 g hg h (mem_Gal_sup.1 hh).2⟩⟩

theorem chain_sup {K L A : Fld} (h : DeRhamReciprocity.Chain K L) (hK : K ≤ A) : DeRhamReciprocity.Chain A (A ⊔ L) := by
  induction h with
  | refl =>
    rw [sup_eq_left.2 hK]
    exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    rename_i E E' _
    refine ih.tail ?_
    have g1 : GalOver (A ⊔ E) (E' ⊔ (A ⊔ E)) := CosetRepresentativeAscent.galOver_L hst le_sup_right
    have e : E' ⊔ (A ⊔ E) = A ⊔ E' := by rw [sup_comm, sup_assoc, sup_eq_right.2 hst.1]
    rwa [e] at g1

end CompositumChainGalois
end FieldEnlargementLabel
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
namespace LabelIndexData
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel

structure LabellingData (p : ℕ) [Fact p.Prime] where
  c : ℕ
  m : ℕ
  L : Fld
  K : Fld
  M : Fld
  σa : Fin c → G
  σb : Fin (2 * m) → G
  B₀ : Finset ℕ
  hc : 0 < c
  hm : 0 < m
  f1 : SplitFieldPair p L K σa B₀
  r2 : IsCosetRepresentativeSystem K M σb
  f0 : SplitFieldPair p L M (prG σa σb) B₀
  le : K ≤ M
  emb : HasManyNonconjugateEmbeddings p L ((c * (2 * m)) ^ 3 + 2)

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

abbrev TowerCosetIndex := Fin d.c × Fin (2 * d.m)

instance neC : NeZero d.c := ⟨by have := d.hc; omega⟩
instance neM : NeZero (2 * d.m) := ⟨by have := d.hm; omega⟩
instance neI : Nonempty (TowerCosetIndex d) := ⟨(⟨0, d.hc⟩, ⟨0, by have := d.hm; omega⟩)⟩

def sg : TowerCosetIndex d → G := prG d.σa d.σb
def relativeDegree₂ : ℕ := d.c * (2 * d.m)
def kk : ℕ := 2 + relativeDegree₂ d ^ 3

def nonconjugateEmbeddings (R : Ideal Zb) : Finset (Qb →+* Ql p) :=
  if h : R.IsMaximal ∧ (p : Zb) ∈ R then Classical.choose (d.emb R h.1 h.2) else ∅
def numberedEmbedding₂ (R : Ideal Zb) (t : Fin (kk d)) : Qb →+* Ql p :=
  if h : kk d ≤ (nonconjugateEmbeddings d R).card then ((nonconjugateEmbeddings d R).equivFin.symm (Fin.castLE h t)).1 else SemistableCompatibility.ConjugateEmbeddingLabel.basePadicEmbedding
def tripleIndexEquiv : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d ≃ Fin (relativeDegree₂ d ^ 3) :=
  (Fintype.equivFin _).trans (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, relativeDegree₂]; ring))
def tpos (T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d) : Fin (kk d) := Fin.natAdd 2 (tripleIndexEquiv d T)
def isPositivePlaceOverP (P : Ideal Zb) : Prop := P.IsMaximal ∧ (p : Zb) ∈ P ∧ liesOverChosenPlace d.L P
def isSpecialEmbedding₂ (j : Qb →+* Ql p) : Prop := ∃ P, isPositivePlaceOverP d P ∧ ∃ t, j = numberedEmbedding₂ d (orbitRepIdeal d.L P) t
def eqv (j j' : Qb →+* Ql p) : Prop := ∃ g ∈ Gal d.L, j' = j.comp (g : Qb →+* Qb)
def rho (j : Qb →+* Ql p) : Qb →+* Ql p :=
  Classical.epsilon fun s => eqv d s j ∧ (isSpecialEmbedding₂ d s ∨ ¬ ∃ s', isSpecialEmbedding₂ d s' ∧ eqv d s' j)
def galoisFactorOfEmbedding₂ (j : Qb →+* Ql p) : G := Classical.epsilon fun g => g ∈ Gal d.L ∧ j = (rho d j).comp (g : Qb →+* Qb)
def xo (j : Qb →+* Ql p) : TowerCosetIndex d := cosetIndexOf (sg d) (Gal d.M) (galoisFactorOfEmbedding₂ d j)
def isOverPositivePlace (j : Qb →+* Ql p) : Prop := liesOverChosenPlace d.L (idealOfEmbedding j)

def ey : Fin (2 * d.m) ≃ Fin d.m × Fin 2 := (finCongr (by ring)).trans finProdFinEquiv.symm
def enc (y : Fin (2 * d.m)) : ℤ × ℤ := (2 * ((ey d y).1 : ℤ) - (d.m - 1), if (ey d y).2 = 0 then -1 else 1)
def swp (r0 : Qb →+* Ql p) : Prop := ∃ P, isPositivePlaceOverP d P ∧ r0 = numberedEmbedding₂ d (orbitRepIdeal d.L P) ⟨1, by unfold kk; omega⟩
def base (r0 : Qb →+* Ql p) (x : TowerCosetIndex d) : ℤ × ℤ := if swp d r0 then ((enc d x.2).1, -(enc d x.2).2) else enc d x.2
def cyclicOrbitSum (f : TowerCosetIndex d → ℤ × ℤ) (g s : TowerCosetIndex d) : ℤ × ℤ :=
  ∑ t ∈ Finset.range (relativeDegree₂ d), f (cosetIndexOf (sg d) (Gal d.M) (sg d g ^ t * sg d s))
def tripleEmbeddingLabel₂ (r0 : Qb →+* Ql p) (T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d) (x : TowerCosetIndex d) : ℤ × ℤ :=
  if T.2.1.1 = T.2.2.1 ∧ cyclicOrbitSum d (base d r0) T.1 T.2.1 = cyclicOrbitSum d (base d r0) T.1 T.2.2 then
    base d r0 (Equiv.swap T.2.1 T.2.2 x)
  else base d r0 x
def isEmbeddingOfTriple (r0 : Qb →+* Ql p) (T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d) : Prop := ∃ P, isPositivePlaceOverP d P ∧ r0 = numberedEmbedding₂ d (orbitRepIdeal d.L P) (tpos d T)
def lab (r0 : Qb →+* Ql p) (x : TowerCosetIndex d) : ℤ × ℤ :=
  if h : ∃ T, isEmbeddingOfTriple d r0 T then tripleEmbeddingLabel₂ d r0 (Classical.choose h) x else base d r0 x
def positiveEmbeddingLabel (j : Qb →+* Ql p) : ℤ × ℤ := lab d (rho d j) (xo d j)
def vv (j : Qb →+* Ql p) : ℤ × ℤ := if isOverPositivePlace d j then positiveEmbeddingLabel d j else -positiveEmbeddingLabel d (j.comp (SemistableCompatibility.ConjugateEmbeddingLabel.cconj : Qb →+* Qb))
def upos (j : Qb →+* Ql p) : ℤ := (placeUnderNumber d.L d.K d.σa (idealOfEmbedding j) : ℤ)
def uu (j : Qb →+* Ql p) : ℤ := if isOverPositivePlace d j then upos d j else -upos d (j.comp (SemistableCompatibility.ConjugateEmbeddingLabel.cconj : Qb →+* Qb))

end LabelIndexData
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
namespace PlaceEmbeddingFamily
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem hLM : d.L ≤ d.M := le_of_tower₅ d.f0.twr
theorem hLK : d.L ≤ d.K := le_of_tower₅ d.f1.twr
theorem isCosetRepresentativeSystem_embeddingField : IsCosetRepresentativeSystem d.L d.M (sg d) := d.f0.cosetRepresentatives

theorem eqv_refl (j : Qb →+* Ql p) : eqv d j j := ⟨1, one_mem _, (comp_one j).symm⟩

theorem eqv_symm {j j' : Qb →+* Ql p} (h : eqv d j j') : eqv d j' j := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [comp_mul, mul_inv_cancel, comp_one]⟩

theorem eqv_trans {j j' j'' : Qb →+* Ql p} (h : eqv d j j') (h' : eqv d j' j'') : eqv d j j'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g * g', mul_mem hg hg', comp_mul j g g'⟩

theorem rho_spec (j : Qb →+* Ql p) :
    eqv d (rho d j) j ∧ (isSpecialEmbedding₂ d (rho d j) ∨ ¬ ∃ s', isSpecialEmbedding₂ d s' ∧ eqv d s' j) := by
  unfold rho
  apply Classical.epsilon_spec (p := fun s => eqv d s j ∧ (isSpecialEmbedding₂ d s ∨ ¬ ∃ s', isSpecialEmbedding₂ d s' ∧ eqv d s' j))
  by_cases h : ∃ s', isSpecialEmbedding₂ d s' ∧ eqv d s' j
  · obtain ⟨s', h1, h2⟩ := h; exact ⟨s', h2, Or.inl h1⟩
  · exact ⟨j, eqv_refl d j, Or.inr h⟩

theorem rho_eq {j j' : Qb →+* Ql p} (h : eqv d j j') : rho d j = rho d j' := by
  have key : ∀ s, eqv d s j ↔ eqv d s j' := fun s =>
    ⟨fun h1 => eqv_trans d h1 h, fun h1 => eqv_trans d h1 (eqv_symm d h)⟩
  simp only [rho, key]

theorem mem_gal_and_eq_comp_representative (j : Qb →+* Ql p) : galoisFactorOfEmbedding₂ d j ∈ Gal d.L ∧ j = (rho d j).comp (galoisFactorOfEmbedding₂ d j : Qb →+* Qb) := by
  unfold galoisFactorOfEmbedding₂
  exact Classical.epsilon_spec (p := fun g => g ∈ Gal d.L ∧ j = (rho d j).comp (g : Qb →+* Qb)) (rho_spec d j).1

theorem rho_comp (j : Qb →+* Ql p) {a : G} (ha : a ∈ Gal d.L) : rho d (j.comp (a : Qb →+* Qb)) = rho d j :=
  (rho_eq d ⟨a, ha, rfl⟩).symm

theorem galoisFactorOfEmbedding_comp₃ (j : Qb →+* Ql p) {a : G} (ha : a ∈ Gal d.L) : galoisFactorOfEmbedding₂ d (j.comp (a : Qb →+* Qb)) = galoisFactorOfEmbedding₂ d j * a := by
  have e1 := (mem_gal_and_eq_comp_representative d (j.comp (a : Qb →+* Qb))).2
  rw [rho_comp d j ha] at e1
  have e2 : j.comp (a : Qb →+* Qb) = (rho d j).comp ((galoisFactorOfEmbedding₂ d j * a : G) : Qb →+* Qb) := by
    rw [← comp_mul, ← (mem_gal_and_eq_comp_representative d j).2]
  exact comp_inj _ (e1.symm.trans e2)

theorem nonconjugateEmbeddings_spec {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) :
    (∀ j ∈ nonconjugateEmbeddings d R, PadicHodge.Ind j R) ∧ kk d ≤ (nonconjugateEmbeddings d R).card ∧
      ∀ j ∈ nonconjugateEmbeddings d R, ∀ j' ∈ nonconjugateEmbeddings d R, ∀ g ∈ Gal d.L, j' = j.comp (g : Qb →+* Qb) → j' = j := by
  unfold nonconjugateEmbeddings
  rw [dif_pos ⟨hR, hp⟩]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (d.emb R hR hp)
  exact ⟨h1, by unfold kk relativeDegree₂; omega, h3⟩

theorem numberedEmbedding_mem₂ {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) (t : Fin (kk d)) : numberedEmbedding₂ d R t ∈ nonconjugateEmbeddings d R := by
  unfold numberedEmbedding₂
  rw [dif_pos (nonconjugateEmbeddings_spec d hR hp).2.1]
  exact ((nonconjugateEmbeddings d R).equivFin.symm _).2

theorem numberedEmbedding_induces₂ {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) (t : Fin (kk d)) : PadicHodge.Ind (numberedEmbedding₂ d R t) R :=
  (nonconjugateEmbeddings_spec d hR hp).1 _ (numberedEmbedding_mem₂ d hR hp t)

theorem numberedEmbedding_injective {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) {t t' : Fin (kk d)}
    (e : numberedEmbedding₂ d R t = numberedEmbedding₂ d R t') : t = t' := by
  unfold numberedEmbedding₂ at e
  rw [dif_pos (nonconjugateEmbeddings_spec d hR hp).2.1, dif_pos (nonconjugateEmbeddings_spec d hR hp).2.1] at e
  exact Fin.castLE_injective _ ((nonconjugateEmbeddings d R).equivFin.symm.injective (Subtype.ext e))

end PlaceEmbeddingFamily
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
namespace FibreLabelReflection
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily

theorem map_univ_comp_equiv {Y Y' β : Type} [Fintype Y] [Fintype Y'] (e : Y ≃ Y') (g : Y' → β) :
    Finset.univ.val.map (fun y => g (e y)) = Finset.univ.val.map g := by
  change Multiset.map (g ∘ e) _ = _
  rw [← Multiset.map_map]
  congr 1
  have := congrArg Finset.val (Finset.map_univ_equiv e)
  rw [Finset.map_val] at this
  exact this

theorem map_mk {α β γ δ : Type} (f₁ : α → γ) (f₂ : β → δ) (s : Multiset α) (t : Multiset β) :
    (s ×ˢ t).map (fun z => (f₁ z.1, f₂ z.2)) = (s.map f₁) ×ˢ (t.map f₂) := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.zero_product]
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, ih, Multiset.map_cons, Multiset.cons_product, Multiset.map_map,
      Multiset.map_map]
    rfl

theorem univ_fin (k : ℕ) (g : ℕ → ℤ) :
    Finset.univ.val.map (fun a : Fin k => g a) = (Multiset.range k).map g := by
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  change ((List.map (g ∘ Fin.val) (List.finRange k) : List ℤ) : Multiset ℤ) = _
  rw [← List.map_map, List.map_coe_finRange_eq_range]
  rfl

theorem univ_two (g : Fin 2 → ℤ) : Finset.univ.val.map g = {g 0, g 1} := by
  rw [Fin.univ_val_map]; rfl

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

def tgt : Multiset (ℤ × ℤ) := ((Multiset.range d.m).map fun l : ℕ => 2 * (l : ℤ) - (d.m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)

theorem map_enc_univ_eq_tgt : Finset.univ.val.map (enc d) = tgt d := by
  have h1 := map_univ_comp_equiv (ey d).symm (enc d)
  have h2 : (fun z => enc d ((ey d).symm z)) = fun z : Fin d.m × Fin 2 =>
      ((fun a : Fin d.m => 2 * ((a : ℕ) : ℤ) - (d.m - 1)) z.1, (fun b : Fin 2 => if b = 0 then (-1 : ℤ) else 1) z.2) := by
    funext z; simp [enc]
  rw [← h1, h2, ← Finset.univ_product_univ, Finset.product_val]
  refine (map_mk (fun a : Fin d.m => 2 * ((a : ℕ) : ℤ) - (d.m - 1)) (fun b : Fin 2 => if b = 0 then (-1 : ℤ) else 1)
    _ _).trans ?_
  unfold tgt
  congr 1
  exact univ_fin d.m (fun l => 2 * (l : ℤ) - (d.m - 1))

def eN : Fin (2 * d.m) ≃ Fin (2 * d.m) :=
  ((ey d).trans ((Fin.revPerm).prodCongr (Equiv.swap 0 1))).trans (ey d).symm
def eF : Fin (2 * d.m) ≃ Fin (2 * d.m) :=
  ((ey d).trans ((Equiv.refl _).prodCongr (Equiv.swap 0 1))).trans (ey d).symm

theorem sw2 (b : Fin 2) : (if Equiv.swap (0 : Fin 2) 1 b = 0 then (-1 : ℤ) else 1) = -(if b = 0 then -1 else 1) := by
  fin_cases b <;> simp

theorem enc_eN_eq_neg (y : Fin (2 * d.m)) : enc d (eN d y) = -enc d y := by
  simp only [enc, eN, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Prod.neg_mk,
    Fin.revPerm_apply, Fin.val_rev, sw2]
  have := ((ey d) y).1.isLt
  congr 1
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem enc_eF_eq_neg_snd (y : Fin (2 * d.m)) : enc d (eF d y) = ((enc d y).1, -(enc d y).2) := by
  simp only [enc, eF, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, sw2]

theorem tgt_neg : (tgt d).map (fun v => -v) = tgt d := by
  rw [← map_enc_univ_eq_tgt, Multiset.map_map]
  have := map_univ_comp_equiv (eN d) (enc d)
  rw [← this]; congr 1; funext y; simp [enc_eN_eq_neg]

end FibreLabelReflection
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
namespace ComplexConjugationSwap
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

abbrev cj : G := SemistableCompatibility.ConjugateEmbeddingLabel.cconj

theorem complexConj_mem_gal_realSubfield₂ (X : Fld) : cj ∈ Gal (kp X) := DworkFamily.BrauerGaloisStep.conj_mem SemistableCompatibility.ConjugateEmbeddingLabel.cconj_spec
theorem cj_notMem_gal_L : cj ∉ Gal d.L := d.f0.fdL.1.cx _ SemistableCompatibility.ConjugateEmbeddingLabel.cconj_spec
theorem cj_notMem_gal_M : cj ∉ Gal d.M := d.f0.fdM.1.cx _ SemistableCompatibility.ConjugateEmbeddingLabel.cconj_spec
theorem complexConj_mul_self_mem_gal : cj * cj ∈ Gal d.M := d.f0.fdM.1.two _ (complexConj_mem_gal_realSubfield₂ _) _ (complexConj_mem_gal_realSubfield₂ _) (cj_notMem_gal_M d) (cj_notMem_gal_M d)

theorem conj_mem_gal_of_mem_totallyReal {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.L) : g * h * g⁻¹ ∈ Gal d.L :=
  PolarisedDeformation.ke.gal_conj_mem_of_maximalReal d.f0.fdL.1 g hg h hh
theorem conj_mem_gal_M {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.M) : g * h * g⁻¹ ∈ Gal d.M := d.f0.gal'.2 g hg h hh
theorem conj_mem_gal_K {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.K) : g * h * g⁻¹ ∈ Gal d.K := d.f1.gal'.2 g hg h hh

theorem isOverPositivePlace_comp (j : Qb →+* Ql p) {a : G} (ha : a ∈ Gal d.L) : isOverPositivePlace d (j.comp (a : Qb →+* Qb)) ↔ isOverPositivePlace d j := by
  unfold isOverPositivePlace; rw [idealOfEmbedding_comp]; exact liesOverChosenPlace_smul_of_mem_gal d.f0.fdL.1 (inv_mem ha)

theorem isOverPositivePlace_comp_complexConj (j : Qb →+* Ql p) : isOverPositivePlace d (j.comp (cj : Qb →+* Qb)) ↔ ¬ isOverPositivePlace d j := by
  unfold isOverPositivePlace; rw [idealOfEmbedding_comp]
  obtain ⟨hP, hp⟩ := idealOfEmbedding_isMaximal_and_mem j
  have h2 := smul_isMaximal_and_prime_mem hP hp cj⁻¹
  refine liesOverChosenPlace_smul_iff_not d.f0.fdL.1 (d.f0.spl _ hP (Or.inr hp)).1 (d.f0.spl _ h2.1 (Or.inr h2.2)).1
    (inv_mem (complexConj_mem_gal_realSubfield₂ _)) fun h => cj_notMem_gal_L d (by simpa using inv_mem h)

theorem special_embedding_unique {s s' : Qb →+* Ql p} (hs : isSpecialEmbedding₂ d s) (hs' : isSpecialEmbedding₂ d s') (h : eqv d s s') : s' = s := by
  obtain ⟨P, ⟨hP, hp, -⟩, t, rfl⟩ := hs
  obtain ⟨P', ⟨hP', hp', -⟩, t', rfl⟩ := hs'
  obtain ⟨g, hg, e⟩ := h
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hP hp
  have hR' := orbitRepIdeal_isMaximal_and_mem d.L hP' hp'
  have i1 := numberedEmbedding_induces₂ d hR.1 hR.2 t
  have i2 := numberedEmbedding_induces₂ d hR'.1 hR'.2 t'
  rw [e] at i2
  have h3 : orbitRepIdeal d.L P' = g⁻¹ • orbitRepIdeal d.L P := ind_unique i2 (LarsenPink.Ind.comp i1 g)
  have hRR : orbitRepIdeal d.L P' = orbitRepIdeal d.L P := by
    calc orbitRepIdeal d.L P' = orbitRepIdeal d.L (orbitRepIdeal d.L P') := (orbitRepIdeal_idem d.L P').symm
      _ = orbitRepIdeal d.L (g⁻¹ • orbitRepIdeal d.L P) := by rw [h3]
      _ = orbitRepIdeal d.L (orbitRepIdeal d.L P) := orbitRepIdeal_smul (inv_mem hg)
      _ = orbitRepIdeal d.L P := orbitRepIdeal_idem d.L P
  rw [hRR] at e ⊢
  exact (nonconjugateEmbeddings_spec d hR.1 hR.2).2.2 _ (numberedEmbedding_mem₂ d hR.1 hR.2 t) _ (numberedEmbedding_mem₂ d hR.1 hR.2 t') g hg e

theorem rho_eq_self_of_special {r : Qb →+* Ql p} (h : isSpecialEmbedding₂ d r) : rho d r = r := by
  obtain ⟨h1, h2⟩ := rho_spec d r
  rcases h2 with h2 | h2
  · exact special_embedding_unique d h h2 (eqv_symm d h1)
  · exact absurd ⟨r, h, eqv_refl d r⟩ h2

theorem kof_eq_one_of_spcl {r : Qb →+* Ql p} (h : isSpecialEmbedding₂ d r) : galoisFactorOfEmbedding₂ d r = 1 := by
  have e := (mem_gal_and_eq_comp_representative d r).2
  rw [rho_eq_self_of_special d h] at e
  exact comp_inj r (e.symm.trans (SemistableCompatibility.EmbeddingIndexInjective.comp_one r).symm)

theorem vpos_comp_eq_lab_of_spcl {r : Qb →+* Ql p} (h : isSpecialEmbedding₂ d r) {a : G} (ha : a ∈ Gal d.L) :
    positiveEmbeddingLabel d (r.comp (a : Qb →+* Qb)) = lab d r (cosetIndexOf (sg d) (Gal d.M) a) := by
  unfold positiveEmbeddingLabel xo
  rw [rho_comp d r ha, rho_eq_self_of_special d h, galoisFactorOfEmbedding_comp₃ d r ha, kof_eq_one_of_spcl d h, one_mul]

theorem eq_and_eq_of_numberedEmbedding_eq {P P' : Ideal Zb} (hP : isPositivePlaceOverP d P) (hP' : isPositivePlaceOverP d P') {t t' : Fin (kk d)}
    (e : numberedEmbedding₂ d (orbitRepIdeal d.L P) t = numberedEmbedding₂ d (orbitRepIdeal d.L P') t') : orbitRepIdeal d.L P = orbitRepIdeal d.L P' ∧ t = t' := by
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hP.1 hP.2.1
  have hR' := orbitRepIdeal_isMaximal_and_mem d.L hP'.1 hP'.2.1
  have i1 := numberedEmbedding_induces₂ d hR.1 hR.2 t
  have i2 := numberedEmbedding_induces₂ d hR'.1 hR'.2 t'
  rw [e] at i1
  have hRR : orbitRepIdeal d.L P = orbitRepIdeal d.L P' := ind_unique i1 i2
  refine ⟨hRR, numberedEmbedding_injective d hR.1 hR.2 ?_⟩
  rw [e, hRR]

theorem indexTriple_unique {r : Qb →+* Ql p} {T T' : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d} (h : isEmbeddingOfTriple d r T) (h' : isEmbeddingOfTriple d r T') : T' = T := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨P', hP', e⟩ := h'
  have h1 := congrArg Fin.val (eq_and_eq_of_numberedEmbedding_eq d hP hP' e).2
  have h2 : ((tripleIndexEquiv d T : Fin (relativeDegree₂ d ^ 3)) : ℕ) = tripleIndexEquiv d T' := by simp [tpos] at h1; omega
  exact ((tripleIndexEquiv d).injective (Fin.ext h2)).symm

theorem lab_eq_labT_of_trp {r : Qb →+* Ql p} {T : TowerCosetIndex d × TowerCosetIndex d × TowerCosetIndex d} (h : isEmbeddingOfTriple d r T) : lab d r = tripleEmbeddingLabel₂ d r T := by
  have hex : ∃ T, isEmbeddingOfTriple d r T := ⟨T, h⟩
  funext x
  unfold LabelIndexData.lab
  rw [dif_pos hex, indexTriple_unique d h (Classical.choose_spec hex)]

theorem lab_eq_base_of_lt_two {P : Ideal Zb} (hP : isPositivePlaceOverP d P) (t : Fin (kk d)) (ht : t.val < 2) :
    lab d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) = base d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) := by
  funext x
  unfold LabelIndexData.lab
  rw [dif_neg]
  rintro ⟨T, P', hP', e⟩
  have := congrArg Fin.val (eq_and_eq_of_numberedEmbedding_eq d hP hP' e).2
  simp [tpos] at this
  omega

theorem swp_numberedEmbedding_iff_eq_one {P : Ideal Zb} (hP : isPositivePlaceOverP d P) (t : Fin (kk d)) :
    swp d (numberedEmbedding₂ d (orbitRepIdeal d.L P) t) ↔ t.val = 1 := by
  constructor
  · rintro ⟨P', hP', e⟩
    have := congrArg Fin.val (eq_and_eq_of_numberedEmbedding_eq d hP hP' e).2
    simpa using this
  · intro h
    exact ⟨P, hP, by congr 1; exact Fin.ext h⟩

theorem upos_comp_of_mem_gal_K (j : Qb →+* Ql p) {k : G} (hk : k ∈ Gal d.K) : upos d (j.comp (k : Qb →+* Qb)) = upos d j := by
  unfold upos; rw [idealOfEmbedding_comp, placeUnderNumber_smul (hLK d) _ (inv_mem hk)]

end ComplexConjugationSwap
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
namespace AntiInvariantWeights
open SemistableCompatibility.MultisetWeightProduct SemistableCompatibility.EmbeddingIndexInjective SemistableCompatibility.FibreBijectionBound SemistableCompatibility.TowerRepresentativeIndex FieldEnlargementLabel LabelIndexData PlaceEmbeddingFamily ComplexConjugationSwap

variable {p : ℕ} [Fact p.Prime] (d : LabellingData p)

theorem wOk_of_anti_invariant (w : (Qb →+* Ql p) → ℤ) (h1 : ∀ τ : Qb →+* Ql p, ∀ g ∈ Gal d.M, w (τ.comp (g : Qb →+* Qb)) = w τ)
    (h2 : ∀ τ : Qb →+* Ql p, w (τ.comp (ComplexConjugationSwap.cj : Qb →+* Qb)) = -w τ) : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {w j}) := by
  intro τ
  refine ⟨fun g hg => by simp only [h1 τ g hg], fun s hs hs' => ?_⟩
  have hc : ComplexConjugationSwap.cj⁻¹ * s ∈ Gal d.M :=
    d.f0.fdM.1.two _ (inv_mem (complexConj_mem_gal_realSubfield₂ _)) _ hs (fun h => cj_notMem_gal_M d (by simpa using inv_mem h)) hs'
  have e : τ.comp (s : Qb →+* Qb) = (τ.comp (ComplexConjugationSwap.cj : Qb →+* Qb)).comp ((ComplexConjugationSwap.cj⁻¹ * s : G) : Qb →+* Qb) := by
    rw [SemistableCompatibility.EmbeddingIndexInjective.comp_mul, mul_inv_cancel_left]
  simp only [e, h1 _ _ hc, h2, Multiset.map_singleton, zero_sub]

theorem cjM {h : G} (hh : h ∈ Gal d.M) : ComplexConjugationSwap.cj⁻¹ * h * ComplexConjugationSwap.cj ∈ Gal d.M := by
  simpa using conj_mem_gal_M d (inv_mem (complexConj_mem_gal_realSubfield₂ _)) hh

theorem comp_complexConj_eq (j : Qb →+* Ql p) (h : G) :
    (j.comp (h : Qb →+* Qb)).comp (ComplexConjugationSwap.cj : Qb →+* Qb) = (j.comp (ComplexConjugationSwap.cj : Qb →+* Qb)).comp ((ComplexConjugationSwap.cj⁻¹ * h * ComplexConjugationSwap.cj : G) : Qb →+* Qb) := by
  rw [SemistableCompatibility.EmbeddingIndexInjective.comp_mul, SemistableCompatibility.EmbeddingIndexInjective.comp_mul]
  congr 2; group

theorem vpos_comp_of_mem_gal_M (j : Qb →+* Ql p) {h : G} (hh : h ∈ Gal d.M) : positiveEmbeddingLabel d (j.comp (h : Qb →+* Qb)) = positiveEmbeddingLabel d j := by
  have hL : h ∈ Gal d.L := Gal_anti (hLM d) hh
  unfold positiveEmbeddingLabel xo
  rw [rho_comp d j hL, galoisFactorOfEmbedding_comp₃ d j hL, cosetIndexOf_mul (hLM d) (isCosetRepresentativeSystem_embeddingField d) (mem_gal_and_eq_comp_representative d j).1 hh]

theorem upos_comp_of_mem_gal_M (j : Qb →+* Ql p) {h : G} (hh : h ∈ Gal d.M) : upos d (j.comp (h : Qb →+* Qb)) = upos d j :=
  upos_comp_of_mem_gal_K d j (Gal_anti d.le hh)

theorem vv_comp_of_mem_gal_M (j : Qb →+* Ql p) {h : G} (hh : h ∈ Gal d.M) : vv d (j.comp (h : Qb →+* Qb)) = vv d j := by
  have hL : h ∈ Gal d.L := Gal_anti (hLM d) hh
  unfold vv
  by_cases hp : isOverPositivePlace d j
  · rw [if_pos ((isOverPositivePlace_comp d j hL).2 hp), if_pos hp, vpos_comp_of_mem_gal_M d j hh]
  · rw [if_neg (fun h' => hp ((isOverPositivePlace_comp d j hL).1 h')), if_neg hp, comp_complexConj_eq, vpos_comp_of_mem_gal_M d _ (cjM d hh)]

theorem uu_comp_of_mem_gal_M (j : Qb →+* Ql p) {h : G} (hh : h ∈ Gal d.M) : uu d (j.comp (h : Qb →+* Qb)) = uu d j := by
  have hL : h ∈ Gal d.L := Gal_anti (hLM d) hh
  unfold uu
  by_cases hp : isOverPositivePlace d j
  · rw [if_pos ((isOverPositivePlace_comp d j hL).2 hp), if_pos hp, upos_comp_of_mem_gal_M d j hh]
  · rw [if_neg (fun h' => hp ((isOverPositivePlace_comp d j hL).1 h')), if_neg hp, comp_complexConj_eq, upos_comp_of_mem_gal_M d _ (cjM d hh)]

theorem comp_conj_comp_conj (j : Qb →+* Ql p) : (j.comp (ComplexConjugationSwap.cj : Qb →+* Qb)).comp (ComplexConjugationSwap.cj : Qb →+* Qb) = j.comp ((ComplexConjugationSwap.cj * ComplexConjugationSwap.cj : G) : Qb →+* Qb) :=
  SemistableCompatibility.EmbeddingIndexInjective.comp_mul _ _ _

theorem vv_comp_cj_eq_neg (j : Qb →+* Ql p) : vv d (j.comp (ComplexConjugationSwap.cj : Qb →+* Qb)) = -vv d j := by
  unfold vv
  by_cases hp : isOverPositivePlace d j
  · rw [if_neg (fun h => (isOverPositivePlace_comp_complexConj d j).1 h hp), if_pos hp, comp_conj_comp_conj, vpos_comp_of_mem_gal_M d j (complexConj_mul_self_mem_gal d)]
  · rw [if_pos ((isOverPositivePlace_comp_complexConj d j).2 hp), if_neg hp, neg_neg]

theorem uu_comp_cj_eq_neg (j : Qb →+* Ql p) : uu d (j.comp (ComplexConjugationSwap.cj : Qb →+* Qb)) = -uu d j := by
  unfold uu
  by_cases hp : isOverPositivePlace d j
  · rw [if_neg (fun h => (isOverPositivePlace_comp_complexConj d j).1 h hp), if_pos hp, comp_conj_comp_conj, upos_comp_of_mem_gal_M d j (complexConj_mul_self_mem_gal d)]
  · rw [if_pos ((isOverPositivePlace_comp_complexConj d j).2 hp), if_neg hp, neg_neg]

theorem wOk_uu : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {uu d j}) := wOk_of_anti_invariant d _ (fun τ _ hg => uu_comp_of_mem_gal_M d τ hg) (uu_comp_cj_eq_neg d)

theorem wOk_vv_fst : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {(vv d j).1}) :=
  wOk_of_anti_invariant d _ (fun τ _ hg => by rw [vv_comp_of_mem_gal_M d τ hg]) (fun τ => by rw [vv_comp_cj_eq_neg d τ, Prod.fst_neg])

theorem wOk_vv_snd : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M 0 (fun j => {(vv d j).2}) :=
  wOk_of_anti_invariant d _ (fun τ _ hg => by rw [vv_comp_of_mem_gal_M d τ hg]) (fun τ => by rw [vv_comp_cj_eq_neg d τ, Prod.snd_neg])

end AntiInvariantWeights
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
