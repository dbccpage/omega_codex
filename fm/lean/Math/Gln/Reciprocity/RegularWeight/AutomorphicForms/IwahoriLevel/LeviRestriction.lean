import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.VanishingIdealSum
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriLeviStatements
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
abbrev UnitaryProductIwahoriOperators (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) : Type :=
  MvPolynomial ((UnitaryTraceFormula.Ix (2 * a) (sPlus S v) ⊕ Fin (a + 1)) ⊕ (UnitaryTraceFormula.Ix (2 * b) (sPlus S v) ⊕ Fin (b + 1))) (Ol p)
def uU (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (k : ℕ) : IwahoriUnitaryHeckeRing p n S v :=
  if h : k < n + 1 then X (Sum.inr ⟨k, h⟩) else 0
def kOne {m : ℕ} (c : Finset (Fin m)) (k : ℕ) : ℕ := (c.filter fun x => x.val < k).card
def iwahoriLeviRestriction (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (c : Finset (Fin (a + b))) : IwahoriUnitaryHeckeRing p (a + b) S v →ₐ[Ol p] UnitaryProductIwahoriOperators p a b S v :=
  aeval (Sum.elim (fun x => rename (Sum.map Sum.inl Sum.inl) (ProductHeckeRing.dlt p a b (sPlus S v) (X x))) fun k =>
    C ((((qu p v : (Ol p)ˣ) ^ (((b * kOne c k + a * (k - kOne c k) : ℕ) : ℤ) - ((kOne c k * (k - kOne c k) : ℕ) : ℤ)) :
      (Ol p)ˣ) : Ol p)) * rename Sum.inl (uU p a S v (kOne c k)) * rename Sum.inr (uU p b S v (k - kOne c k)))
def iwahoriSatakePair (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (j₁ j₂ : ℤ) : UnitaryProductIwahoriOperators p a b S v →ₐ[Ol p] MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p) :=
  aeval (Sum.elim (fun i => rename Sum.inl (twistedIwahoriSiegelSatake p a S v j₁ (X i))) fun i => rename Sum.inr (twistedIwahoriSiegelSatake p b S v j₂ (X i)))
end IwahoriLeviStatements
open IwahoriLeviStatements
def HeckeProdI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (v : Pl F) (c : Finset (Fin (a + b))), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → v ∉ S → cP v ≠ v → c.card = a →
  (satI p a b S v c).comp (twistedIwahoriSiegelSatake p (a + b) S v 0) = (iwahoriSatakePair p a b S v b 0).comp (iwahoriLeviRestriction p a b S v c)
def PtSumI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (a b : ℕ) (S : Finset (Pl F)) (v : Pl F), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S →
  cP v ≠ v → ∀ (c : Finset (Fin (a + b))), c.card = a → ∀ (x₁ : IwahoriRefinedGaloisPoint p ι E₀ a S v) (x₂ : IwahoriRefinedGaloisPoint p ι E₀ b S v),
  ∃ y : IwahoriRefinedGaloisPoint p ι E₀ (a + b) S v, ∀ i, MvPolynomial.eval (Sum.elim y.b y.u) (X i) =
    MvPolynomial.eval (Sum.elim (Sum.elim x₁.b x₁.u) (Sum.elim x₂.b x₂.u)) (iwahoriLeviRestriction p a b S v c (X i))
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriLeviAssembly
open IwahoriLeviStatements
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem iwahoriSatakePair_rename_inl (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (j₁ j₂ : ℤ) (t : IwahoriUnitaryHeckeRing p a S v) :
    iwahoriSatakePair p a b S v j₁ j₂ (rename Sum.inl t) = rename Sum.inl (twistedIwahoriSiegelSatake p a S v j₁ t) := by
  have : (iwahoriSatakePair p a b S v j₁ j₂).comp (rename Sum.inl) = (rename Sum.inl).comp (twistedIwahoriSiegelSatake p a S v j₁) :=
    MvPolynomial.algHom_ext fun i => by simp [iwahoriSatakePair]
  exact DFunLike.congr_fun this t

theorem iwahoriSatakePair_rename_inr (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (j₁ j₂ : ℤ) (t : IwahoriUnitaryHeckeRing p b S v) :
    iwahoriSatakePair p a b S v j₁ j₂ (rename Sum.inr t) = rename Sum.inr (twistedIwahoriSiegelSatake p b S v j₂ t) := by
  have : (iwahoriSatakePair p a b S v j₁ j₂).comp (rename Sum.inr) = (rename Sum.inr).comp (twistedIwahoriSiegelSatake p b S v j₂) :=
    MvPolynomial.algHom_ext fun i => by simp [iwahoriSatakePair]
  exact DFunLike.congr_fun this t

theorem dltI_rename_inl (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (c : Finset (Fin (a + b)))
    (t : HeckeRingUnitaryAwayS p (2 * (a + b)) (sPlus S v)) :
    iwahoriLeviRestriction p a b S v c (rename Sum.inl t) = rename (Sum.map Sum.inl Sum.inl) (ProductHeckeRing.dlt p a b (sPlus S v) t) := by
  have : (iwahoriLeviRestriction p a b S v c).comp (rename Sum.inl) =
      (rename (Sum.map Sum.inl Sum.inl)).comp (ProductHeckeRing.dlt p a b (sPlus S v)) :=
    MvPolynomial.algHom_ext fun i => by simp [iwahoriLeviRestriction]
  exact DFunLike.congr_fun this t

theorem sPlus_conj (S : Finset (Pl F)) (v : Pl F) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hcv : cP v ≠ v) :
    ∀ w ∈ sPlus S v, cP w ≠ w ∧ cP w ∈ sPlus S v := by
  intro w hw
  simp only [sPlus, Finset.mem_insert] at hw ⊢
  rcases hw with rfl | rfl | hw
  · exact ⟨hcv, Or.inr (Or.inl rfl)⟩
  · rw [UnitaryLift.conjPlace_conjPlace₆]; exact ⟨fun h => hcv h.symm, Or.inl rfl⟩
  · exact ⟨(hS w hw).1, Or.inr (Or.inr (hS w hw).2)⟩

theorem placesOver_subset_enlarged (S : Finset (Pl F)) (v : Pl F) (hp : UnitaryTraceFormula.ovP F p ⊆ S) : UnitaryTraceFormula.ovP F p ⊆ sPlus S v :=
  fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hp hx))

abbrev IxU (n : ℕ) (S : Finset (Pl F)) (v : Pl F) : Type := UnitaryTraceFormula.Ix (2 * n) (sPlus S v) ⊕ Fin (n + 1)
end IwahoriLeviAssembly
end WeightedShifting

namespace WeightedShifting
namespace IwahoriLeviAssembly
open IwahoriLeviStatements
theorem asm (hH : HeckeProdI) (hP : PtSumI) (hG : GenDiv) (hK : PairVanishingIdealSum) : FamProdI := by
  intro F _ _ p _ ι E₀ a b S v ha hb hS hp hv hcv
  have hS' := sPlus_conj S v hS hcv
  have hp' := placesOver_subset_enlarged p S v hp
  refine ⟨b, 0, ?_⟩
  intro ℓ J₁ J₂ _ _ x₁ x₂ hℓ hsp
  choose y hy using fun t : J₁ × J₂ × {c : Finset (Fin (a + b)) // c.card = a} =>
    hP F p ι E₀ a b S v ha hb hS hp hv hcv t.2.2.1 t.2.2.2 (x₁ t.1) (x₂ t.2.1)
  refine ⟨J₁ × J₂ × {c : Finset (Fin (a + b)) // c.card = a}, inferInstance, y, ?_⟩
  intro c hc
  obtain ⟨c', hc'⟩ := hG F p a b (sPlus S v) ℓ ha hb hS' hp' hℓ hsp
  have hfac := hH F p a b S v c hS hv hcv hc
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  simp only [Ideal.mem_comap]
  have e1 : satI p a b S v c (twistedIwahoriSiegelSatake p (a + b) S v 0 (d * ((p : IwahoriUnitaryHeckeRing p (a + b) S v) *
      rename Sum.inl (gen p (2 * (a + b)) (sPlus S v) ℓ)) * s)) = iwahoriSatakePair p a b S v b 0 (iwahoriLeviRestriction p a b S v c
      (d * ((p : IwahoriUnitaryHeckeRing p (a + b) S v) * rename Sum.inl (gen p (2 * (a + b)) (sPlus S v) ℓ)) * s)) :=
    DFunLike.congr_fun hfac _
  rw [e1]
  have hz : iwahoriLeviRestriction p a b S v c s ∈ (iwahoriFamilyVanishingIdeal p ι x₁).map (rename Sum.inl) ⊔ (iwahoriFamilyVanishingIdeal p ι x₂).map (rename Sum.inr) := by
    refine hK p _ _ J₁ J₂ (fun j => Sum.elim (x₁ j).b (x₁ j).u) (fun k => Sum.elim (x₂ k).b (x₂ k).u) _ fun j k => ?_
    have hev : (aeval (Sum.elim (Sum.elim (x₁ j).b (x₁ j).u) (Sum.elim (x₂ k).b (x₂ k).u))).comp (iwahoriLeviRestriction p a b S v c) =
        aeval (Sum.elim (y (j, k, ⟨c, hc⟩)).b (y (j, k, ⟨c, hc⟩)).u) :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X]
        exact (hy (j, k, ⟨c, hc⟩) i).symm.trans (by simp)
    have h3 : MvPolynomial.eval (Sum.elim (Sum.elim (x₁ j).b (x₁ j).u) (Sum.elim (x₂ k).b (x₂ k).u))
        (iwahoriLeviRestriction p a b S v c s) = MvPolynomial.eval (Sum.elim (y (j, k, ⟨c, hc⟩)).b (y (j, k, ⟨c, hc⟩)).u) s :=
      DFunLike.congr_fun hev s
    rw [h3]
    exact (Ideal.mem_iInf.1 hs) (j, k, ⟨c, hc⟩)
  have hk := FamilyProductAssembly.key p (rename Sum.inl (gen p (2 * a) (sPlus S v) ℓ) : IwahoriUnitaryHeckeRing p a S v)
    (rename Sum.inl (gen p (2 * b) (sPlus S v) ℓ) : IwahoriUnitaryHeckeRing p b S v) _ _ _ hz
  have e2 : iwahoriLeviRestriction p a b S v c (d * ((p : IwahoriUnitaryHeckeRing p (a + b) S v) * rename Sum.inl (gen p (2 * (a + b)) (sPlus S v) ℓ)) * s) =
      iwahoriLeviRestriction p a b S v c d * rename (Sum.map Sum.inl Sum.inl) c' *
        ((p : UnitaryProductIwahoriOperators p a b S v) * (rename Sum.inl (rename Sum.inl (gen p (2 * a) (sPlus S v) ℓ) : IwahoriUnitaryHeckeRing p a S v) *
          rename Sum.inr (rename Sum.inl (gen p (2 * b) (sPlus S v) ℓ) : IwahoriUnitaryHeckeRing p b S v)) * iwahoriLeviRestriction p a b S v c s) := by
    rw [map_mul, map_mul, map_mul, dltI_rename_inl, hc', map_natCast, map_mul, map_mul, rename_rename, rename_rename,
      rename_rename, rename_rename]
    rw [show (Sum.map Sum.inl Sum.inl ∘ Sum.inl : UnitaryTraceFormula.Ix (2 * a) (sPlus S v) → IxU a S v ⊕ IxU b S v) = Sum.inl ∘ Sum.inl
      from rfl, show (Sum.map Sum.inl Sum.inl ∘ Sum.inr : UnitaryTraceFormula.Ix (2 * b) (sPlus S v) → IxU a S v ⊕ IxU b S v) =
      Sum.inr ∘ Sum.inl from rfl]
    ring
  rw [e2, map_mul]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 hk
  rw [← huw, map_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · have H1 : (gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)).map (rename (R := Ol p) (Sum.inl (β := IxU b S v))) ≤
        Ideal.comap (iwahoriSatakePair p a b S v b 0) (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)).map (twistedIwahoriSiegelSatake p a S v b)).map (rename Sum.inl)) := by
      rw [Ideal.map_le_iff_le_comap]; intro t ht
      simp only [Ideal.mem_comap, iwahoriSatakePair_rename_inl]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
    exact H1 hu
  · have H2 : (gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)).map (rename (R := Ol p) (Sum.inr (α := IxU a S v))) ≤
        Ideal.comap (iwahoriSatakePair p a b S v b 0) (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)).map (twistedIwahoriSiegelSatake p b S v 0)).map (rename Sum.inr)) := by
      rw [Ideal.map_le_iff_le_comap]; intro t ht
      simp only [Ideal.mem_comap, iwahoriSatakePair_rename_inr]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
    exact H2 hw
end IwahoriLeviAssembly
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriHeckeProduct
open IwahoriLeviStatements
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem kOne_le {m : ℕ} (c : Finset (Fin m)) (k : ℕ) : kOne c k ≤ k := by
  unfold kOne
  calc (c.filter fun x => x.val < k).card ≤ (Finset.univ.filter fun x : Fin m => x.val < k).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ c))
    _ = min m k := Fin.card_filter_val_lt
    _ ≤ k := min_le_right _ _

theorem sub_kOne_le {a b : ℕ} (c : Finset (Fin (a + b))) (hc : c.card = a) (k : ℕ) (hk : k ≤ a + b) :
    k - kOne c k ≤ b := by
  have hT : (Finset.univ.filter fun x : Fin (a + b) => x.val < k).card = k := by
    rw [Fin.card_filter_val_lt]; omega
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x : Fin (a + b) => x.val < k)
    (fun x => x ∈ c)
  have h2 : ((Finset.univ.filter fun x : Fin (a + b) => x.val < k).filter fun x => x ∈ c) = c.filter fun x => x.val < k := by
    ext x; simp [and_comm]
  have h3 : (((Finset.univ.filter fun x : Fin (a + b) => x.val < k).filter fun x => x ∉ c)).card ≤ cᶜ.card :=
    Finset.card_le_card fun x hx => by simp at hx ⊢; exact hx.2
  rw [Finset.card_compl, Fintype.card_fin, hc] at h3
  rw [h2, hT] at h1
  unfold kOne; omega

theorem iwahoriSiegelSatake_uU (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) (k : ℕ) :
    twistedIwahoriSiegelSatake p n S v j (uU p n S v k) = C ((((qu p v : (Ol p)ˣ) ^ ((k : ℤ) * n + j * k)) : (Ol p)ˣ) : Ol p) * uVar p n S v k := by
  unfold uU
  split_ifs with h
  · simp [twistedIwahoriSiegelSatake]
  · simp [uVar, h]

theorem iwahoriSatake_comp_rename (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (c : Finset (Fin (a + b))) :
    (satI p a b S v c).comp (rename Sum.inl) = (rename (Sum.map Sum.inl Sum.inl)).comp (parabolicSatake p a b (sPlus S v)) :=
  MvPolynomial.algHom_ext fun i => by simp [satI]

theorem iwahoriSatakePair_comp_rename (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (j₁ j₂ : ℤ) :
    (iwahoriSatakePair p a b S v j₁ j₂).comp (rename (Sum.map Sum.inl Sum.inl)) =
      (rename (Sum.map Sum.inl Sum.inl)).comp (ProductHeckeRing.sU p a b (sPlus S v) j₁ j₂) :=
  MvPolynomial.algHom_ext fun i => by
    rcases i with i | i <;> simp [iwahoriSatakePair, ProductHeckeRing.sU, twistedIwahoriSiegelSatake, rename_rename] <;> rfl

theorem hC {σ τ : Type} (f : MvPolynomial σ (Ol p) →ₐ[Ol p] MvPolynomial τ (Ol p)) (x : Ol p) : f (C x) = C x := by
  have := f.commutes x
  simpa [MvPolynomial.algebraMap_eq] using this

theorem aux {σ : Type} (a1 a2 b1 b2 b3 : Ol p) (R1 R2 : MvPolynomial σ (Ol p)) (h : a1 * a2 = b1 * b2 * b3) :
    C a1 * (C a2 * R1 * R2) = C b1 * (C b2 * R1) * (C b3 * R2) := by
  have e : C a1 * C a2 = (C b1 * C b2 * C b3 : MvPolynomial σ (Ol p)) := by rw [← C_mul, ← C_mul, ← C_mul, h]
  linear_combination (R1 * R2) * e

end IwahoriHeckeProduct
end WeightedShifting

namespace WeightedShifting
namespace IwahoriHeckeProduct
open IwahoriLeviStatements
theorem heckeProdI : HeckeProdI := by
  intro F _ _ p _ a b S v c hS hv hcv hc
  have hH := HeckePolynomialProduct.heckeProd F p a b (sPlus S v) (IwahoriLeviAssembly.sPlus_conj S v hS hcv)
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with x | k
  · have e1 := DFunLike.congr_fun (iwahoriSatake_comp_rename p a b S v c) (siegelSatake p (a + b) (sPlus S v) 0 (X x))
    have e2 := DFunLike.congr_fun hH (X x)
    have e3 := DFunLike.congr_fun (iwahoriSatakePair_comp_rename p a b S v b 0) (ProductHeckeRing.dlt p a b (sPlus S v) (X x))
    simp only [AlgHom.comp_apply] at e1 e2 e3 ⊢
    have e4 : twistedIwahoriSiegelSatake p (a + b) S v 0 (X (Sum.inl x)) = rename Sum.inl (siegelSatake p (a + b) (sPlus S v) 0 (X x)) := by
      simp [twistedIwahoriSiegelSatake]
    have e5 : iwahoriLeviRestriction p a b S v c (X (Sum.inl x)) =
        rename (Sum.map Sum.inl Sum.inl) (ProductHeckeRing.dlt p a b (sPlus S v) (X x)) := by simp [iwahoriLeviRestriction]
    rw [e4, e1, e2, e5, e3]
  · have hk1 := kOne_le c (k : ℕ)
    have hk2 := sub_kOne_le c hc (k : ℕ) (by have := k.isLt; omega)
    simp only [AlgHom.comp_apply]
    have e1 : twistedIwahoriSiegelSatake p (a + b) S v 0 (X (Sum.inr k)) =
        C ((((qu p v : (Ol p)ˣ) ^ ((k : ℤ) * ((a + b : ℕ) : ℤ) + 0 * k)) : (Ol p)ˣ) : Ol p) * X (Sum.inr k) := by
      have hk3 : (k : ℕ) ≤ a + b := by have := k.isLt; omega
      simp [twistedIwahoriSiegelSatake, uVar, hk3]
    have e3 : satI p a b S v c (X (Sum.inr k)) = C ((qu p v : Ol p) ^ (kOne c k * (b - (k - kOne c k)))) *
        rename Sum.inl (uVar p a S v (kOne c k)) * rename Sum.inr (uVar p b S v (k - kOne c k)) := by
      simp only [satI, aeval_X, Sum.elim_inr]; rfl
    rw [e1, map_mul, e3, hC]
    simp only [iwahoriLeviRestriction, aeval_X, Sum.elim_inr]
    rw [map_mul, map_mul, hC, IwahoriLeviAssembly.iwahoriSatakePair_rename_inl, IwahoriLeviAssembly.iwahoriSatakePair_rename_inr, iwahoriSiegelSatake_uU, iwahoriSiegelSatake_uU, map_mul, map_mul, hC, hC]
    apply aux
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add, ← zpow_add]
    congr 2
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hk2]
    ring
end IwahoriHeckeProduct
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem famProdI_holds (hP : PtSumI) : FamProdI :=
  IwahoriLeviAssembly.asm IwahoriHeckeProduct.heckeProdI hP GenericElementDivisibility.genDiv BezoutPairVanishingKernel.pairVanishingIdealSum_holds
end WeightedShifting
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
open scoped Classical
noncomputable section
namespace WeightedShifting.IwahoriHeckePolynomialCharpoly
open CyclotomicTwistAssembly (cpow_mul_zpow_eq q0 zne)

lemma sub_plus {F : Fld} [NumberField F] [IsCMField F] (S : Finset (Pl F)) (v : Pl F) : S ⊆ sPlus S v :=
  fun _ hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)

lemma hp_pol {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (w : Pl F) (M δ : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial n w M * (δ.map fun z => X - C z).prod =
      AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map ((SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2) * ·) + δ) := by
  rw [UnitaryTraceFormula.HeckePolynomialLimits.HP_map, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_add, Multiset.prod_add]

lemma cp0 {F : Fld} [NumberField F] (w : Pl F) (c : ℂ) : (SymplecticTransfer.qv w : ℂ) ^ c ≠ 0 := fun h =>
  q0 w ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem main : DivGalI := by
  intro hD hP F _ _ p _ ι E₀ N S v α β e₀ e₁ γ hB hN hS hvS hcv hvp hspv hγ hc0 hR
  have hoff : ∀ w, w ∉ ((sPlus S v : Finset (Pl F)) : Set (Pl F)) → w ∉ UnitaryTraceFormula.ovP F p :=
    fun w hw h => hw (sub_plus S v (hS h))
  have hv0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := q0 v
  set Gv : Multiset ℂ := (Finset.univ.val.map γ).map fun x => (SymplecticTransfer.qv v : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) *
    (x * (SymplecticTransfer.qv v : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2)) with hGv
  have hG0 : (0 : ℂ) ∉ Gv := fun h => by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact mul_ne_zero (cp0 v _) (mul_ne_zero (hγ j) (cp0 v _)) e
  have hGc : Gv.card = N := by simp [hGv]
  have h1 : ∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p), UnitaryTraceFormula.AtS ι E₀ ((sPlus S v : Finset (Pl F)) : Set (Pl F))
      (fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2)) +
        ((β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₁ : ℂ) - (N : ℂ) / 2))).map (· * ((SymplecticTransfer.qv w : ℂ) ^ (-2 : ℤ)) ^ i)) R ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ D : Multiset ℂ,
        (AutomorphyLiftingStatement.gen R φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Gv + D)) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ t ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R t).val - 1) := by
    intro i hi
    obtain ⟨R, hRa, hRv, hRn⟩ := hR i hi
    obtain ⟨c, hc1, hc2⟩ := InverseCyclotomicCharacter.cyc F p ι (-(i : ℤ))
    refine ⟨TensorProductLifting.tw R (TwistedUnipotentInertia.th c), ?_, fun o φ hφ => ?_,
      fun o t ht => TwistedUnipotentInertia.tw_nil ι (hc2 v o hvp) ht (hRn o t ht)⟩
    · have h' := TwistedUnipotentInertia.tw_at ι (y := fun w => (SymplecticTransfer.qv w : ℂ) ^ (-(i : ℤ))) hRa hc1
        fun w o hw _ => hc2 w o (hoff w hw)
      convert h' using 1
      funext w
      simp only [Multiset.map_add, Multiset.map_map]
      congr 1 <;> refine Multiset.map_congr rfl fun x _ => ?_ <;> simp only [Function.comp_apply]
      · rw [mul_assoc, cpow_mul_zpow_eq (q0 w) (-(i : ℤ)) (x := ((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2) (y := (e₀ : ℂ) - (N : ℂ) / 2)
          (by push_cast; ring)]
      · rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_assoc]
        congr 1
        rw [cpow_mul_zpow_eq (q0 w) (-2 * (i : ℤ)) (x := (e₁ : ℂ) - (N : ℂ) / 2) (y := (e₁ : ℂ) - (N : ℂ) / 2 - 2 * i)
            (by push_cast; ring),
          cpow_mul_zpow_eq (q0 w) (-(i : ℤ)) (x := ((e₁ - i : ℤ) : ℂ) - (N : ℂ) / 2) (y := (e₁ : ℂ) - (N : ℂ) / 2 - 2 * i)
            (by push_cast; ring)]
    · obtain ⟨δ, hδ⟩ := hRv o φ hφ
      rw [hp_pol] at hδ
      refine ⟨δ.map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(i : ℤ))), ?_⟩
      rw [TwistedUnipotentInertia.tw_frob ι (hc2 v o hvp) hφ hδ, Multiset.map_add]
      refine congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (congrArg (· + _) ?_)
      rw [hGv]
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp_apply]
      rw [mul_assoc, mul_assoc, cpow_mul_zpow_eq hv0 (-(i : ℤ)) (x := ((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2)
        (y := (e₀ : ℂ) - (N : ℂ) / 2) (by push_cast; ring)]
  obtain ⟨s, hs1, hs2⟩ := InverseCyclotomicCharacter.cyc F p ι (-2)
  have hne : ∀ (w : Pl F) (c : ℂ) (M : Multiset ℂ), 0 ∉ M → 0 ∉ M.map (· * (SymplecticTransfer.qv w : ℂ) ^ c) := by
    intro w c M hM h
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    rcases mul_eq_zero.1 e with e | e
    · exact hM (e ▸ hx)
    · exact cp0 w c e
  obtain ⟨r, hr, hrv, hrn⟩ := IwahoriTwistFamilyCore.coreI hD hP ι (S := sPlus S v)
    (a := fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2)))
    (b := fun w => (β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₁ : ℂ) - (N : ℂ) / 2)))
    (z := fun w => (SymplecticTransfer.qv w : ℂ) ^ (-2 : ℤ)) (s := s) (v := v) (Gv := Gv) hB
    (fun w hw => by
      obtain ⟨a1, a2, a3, a4⟩ := hc0 w hw
      exact ⟨by simp [a1], by simp [a2], hne w _ _ a3, hne w _ _ a4, fun e he => zne w he⟩)
    hs1 (fun w o hw _ => hs2 w o (hoff w hw)) (fun o => hs2 v o hvp) (zpow_ne_zero _ hv0)
    (fun e he => zne v he) hG0 hGc h1
  obtain ⟨c, hc1, hc2⟩ := InverseCyclotomicCharacter.cyc F p ι (-e₀)
  refine ⟨TensorProductLifting.tw r (TwistedUnipotentInertia.th c), ?_, fun o φ hφ => ?_,
    fun o t ht => TwistedUnipotentInertia.tw_nil ι (hc2 v o hvp) ht (hrn o t ht)⟩
  · have h' := TwistedUnipotentInertia.tw_at ι (y := fun w => (SymplecticTransfer.qv w : ℂ) ^ (-e₀)) hr hc1 fun w o hw _ => hc2 w o (hoff w hw)
    convert h' using 1
    funext w
    simp only [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id' (α w)]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    have e1 : (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2) * ((SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (-e₀)) = 1 := by
      rw [← mul_assoc, ← Complex.cpow_add _ _ (q0 w),
        cpow_mul_zpow_eq (q0 w) (-e₀) (x := (e₀ : ℂ) - (N : ℂ) / 2 + (N : ℂ) / 2) (y := 0) (by push_cast; ring), Complex.cpow_zero]
    rw [mul_assoc, mul_assoc, e1, mul_one]
  · rw [TwistedUnipotentInertia.tw_frob ι (hc2 v o hvp) hφ (hrv o φ hφ), UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    refine congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ?_
    rw [hGv]
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    have e2 : (SymplecticTransfer.qv v : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * (SymplecticTransfer.qv v : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2) *
        (SymplecticTransfer.qv v : ℂ) ^ (-e₀) = (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) := by
      rw [← Complex.cpow_add _ _ hv0, cpow_mul_zpow_eq hv0 (-e₀) (x := (((2 * N : ℕ) : ℂ) - 1) / 2 + ((e₀ : ℂ) - (N : ℂ) / 2))
        (y := ((N : ℂ) - 1) / 2) (by push_cast; ring)]
    linear_combination γ x * e2

end WeightedShifting.IwahoriHeckePolynomialCharpoly
end
end
section
namespace WeightedShifting
theorem divGalI_holds : DivGalI := IwahoriHeckePolynomialCharpoly.main
end WeightedShifting
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.IwahoriEigenvalueEvaluation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def eu (n : ℕ) (S' : Finset (Pl F)) (v : Pl F) (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p) (uu : Fin (n + 1) → Ol p) :
    Pl F × ℕ → Ol p := fun x =>
  if h : x.1 = v ∧ x.2 < n + 1 then uu ⟨x.2, h.2⟩ else UnitaryTraceFormula.HeckePolynomialLimits.extendHeckeSystemByZero S' (2 * n) bb x
def sbu (n : ℕ) (S' : Finset (Pl F)) (v : Pl F) : Pl F × ℕ → MvPolynomial (UnitaryTraceFormula.Ix (2 * n) S' ⊕ Fin (n + 1)) (Ol p) :=
  fun x => if h : x.1 = v ∧ x.2 < n + 1 then MvPolynomial.X (Sum.inr ⟨x.2, h.2⟩)
    else MvPolynomial.rename Sum.inl (UnitaryTraceFormula.HeckePolynomialLimits.heckeCoefficientSubstitution S' (2 * n) x)

lemma evU {n : ℕ} {S' : Finset (Pl F)} {v : Pl F} (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p) (uu : Fin (n + 1) → Ol p)
    (Q : MvPolynomial (Pl F × ℕ) (Ol p)) :
    MvPolynomial.eval (Sum.elim bb uu) (MvPolynomial.bind₁ (sbu n S' v) Q) = MvPolynomial.eval (eu n S' v bb uu) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add q r a b => simp [a, b]
  | mul_X q i a =>
    simp only [map_mul, a, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
    congr 1
    simp only [sbu, eu]
    split_ifs
    · simp
    · rw [MvPolynomial.eval_rename, Sum.elim_comp_inl]
      have := UnitaryTraceFormula.HeckePolynomialLimits.eval_bind_heckeCoefficientSubstitution bb (MvPolynomial.X i)
      rwa [MvPolynomial.bind₁_X_right, MvPolynomial.eval_X] at this

lemma eu_eq_extF_of_not_mem {n : ℕ} {S' : Finset (Pl F)} {v : Pl F} (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p) (uu : Fin (n + 1) → Ol p)
    (hv : v ∈ S') {w : Pl F} (hw : w ∉ S') (i : ℕ) : eu n S' v bb uu (w, i) = UnitaryTraceFormula.HeckePolynomialLimits.extendHeckeSystemByZero S' (2 * n) bb (w, i) := by
  simp only [eu]
  rw [dif_neg]
  rintro ⟨rfl, -⟩
  exact hw hv

lemma eu_apply_self {n : ℕ} {S' : Finset (Pl F)} {v : Pl F} (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p) (uu : Fin (n + 1) → Ol p)
    (i : Fin (n + 1)) : eu n S' v bb uu (v, (i : ℕ)) = uu i := by
  rw [eu, dif_pos ⟨rfl, i.2⟩]

lemma heckePolynomial_eq_at_split_place (ι : Ql p ≃+* ℂ) {n : ℕ} {S' : Finset (Pl F)} {v : Pl F} {lam : Pl F → Multiset ℂ}
    {bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p} (uu : Fin (n + 1) → Ol p) (h : UnitaryTraceFormula.IsEv ι lam bb) (hv : v ∈ S') {w : Pl F}
    (hw : w ∉ S') (hs : cP w ≠ w) :
    UnitaryTraceFormula.NormalizedHeckePolynomial (2 * n) w (lam w) = UnitarySimilitudeShimura.hpoly (2 * n) (UnitarySimilitudeShimura.qw w) fun i => ι (eu n S' v bb uu (w, i)) := by
  rw [UnitaryTraceFormula.HeckePolynomialLimits.heckePolynomial_eq_extendHeckeSystemByZero ι h hw hs]
  congr 1
  funext i
  rw [eu_eq_extF_of_not_mem bb uu hv hw]

lemma evT {n : ℕ} {S' : Finset (Pl F)} {v : Pl F} (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p) (uu : Fin (n + 1) → Ol p)
    {r : Rep (2 * n) (Ol p)} (hr : IsHom (Gal F) r) (g0 : Gal F) (Q : MvPolynomial (ℕ ⊕ Fin (n + 1)) (Ql p)) :
    MvPolynomial.eval (fun i => ((Sum.elim (eu n S' v bb uu) fun g : Gal F => (r g).val.trace) i : Ql p))
      (MvPolynomial.rename (Sum.elim (fun j => Sum.inr (g0 ^ j)) fun i : Fin (n + 1) => Sum.inl (v, (i : ℕ))) Q) =
    MvPolynomial.eval (Sum.elim (fun j => ((AutomorphyLiftingStatement.gen r (g0 : G)).val ^ j).trace) fun i => (uu i : Ql p)) Q := by
  rw [MvPolynomial.eval_rename]
  congr 2
  funext z
  cases z with
  | inl j =>
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Subgroup.coe_pow]
    exact (UnitarySimilitudeShimura.Cg.tr_pow hr g0.2 j).symm
  | inr i =>
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    rw [eu_apply_self]
end WeightedShifting.IwahoriEigenvalueEvaluation
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.HeckePolynomialProductDivisibility
variable {F : Fld} [NumberField F] [IsCMField F]

def cc (v : Pl F) (N : ℕ) : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2)
def ee (v : Pl F) (N k : ℕ) : ℂ := NonPolarizableAndCovers.refinementEigenvalue v (fun _ : Fin N => (1 : ℂ)) (NonPolarizableAndCovers.fundamentalCoweight N k)

lemma complex_residueCard_ne_zero (v : Pl F) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by
  rw [UnitaryTraceFormula.HeckePolynomialLimits.cast_residueCard_eq]; exact UnitaryTraceFormula.HeckePolynomialLimits.q_ne v

lemma cpow_ne (v : Pl F) (z : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => complex_residueCard_ne_zero v h.1

lemma cc_ne (v : Pl F) (N : ℕ) : cc v N ≠ 0 := cpow_ne v _

lemma iwahoriEigenvalue_eq_mul_prod_zpow (v : Pl F) {N : ℕ} (α : Fin N → ℂ) (a : Fin N → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue v α a = NonPolarizableAndCovers.refinementEigenvalue v (fun _ => (1 : ℂ)) a * ∏ i, α i ^ a i := by
  rw [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.refinementEigenvalue]
  simp only [one_zpow, Finset.prod_const_one, mul_one]

lemma localHeckeScalar_ne_zero (v : Pl F) (N k : ℕ) : ee v N k ≠ 0 := by
  simp only [ee, NonPolarizableAndCovers.refinementEigenvalue, one_zpow, Finset.prod_const_one, mul_one]
  exact cpow_ne v _

lemma prod_ne {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (a : Fin N → ℤ) : ∏ i, α i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hα i)

lemma iwahoriEigenvalue_ne_zero₂ (v : Pl F) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (k : ℕ) : NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N k) ≠ 0 := by
  rw [iwahoriEigenvalue_eq_mul_prod_zpow]; exact mul_ne_zero (localHeckeScalar_ne_zero v N k) (prod_ne α hα _)

lemma prod_pow_fundamentalCoweight_succ {N : ℕ} (α : Fin N → ℂ) (k : ℕ) (hk : k < N) :
    ∏ i, α i ^ NonPolarizableAndCovers.fundamentalCoweight N (k + 1) i = (∏ i, α i ^ NonPolarizableAndCovers.fundamentalCoweight N k i) * α ⟨k, hk⟩ := by
  have e : ∏ i, (if i = (⟨k, hk⟩ : Fin N) then α i else 1) = α ⟨k, hk⟩ := by simp
  rw [← e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < k
  · have h1 : i ≠ ⟨k, hk⟩ := fun h => by rw [h] at hi; exact lt_irrefl _ hi
    simp [NonPolarizableAndCovers.fundamentalCoweight, hi, h1, show (i : ℕ) < k + 1 by omega]
  · by_cases he : (i : ℕ) = k
    · have h1 : i = ⟨k, hk⟩ := Fin.ext he
      subst h1
      simp [NonPolarizableAndCovers.fundamentalCoweight]
    · have h1 : i ≠ ⟨k, hk⟩ := fun h => he (by rw [h])
      simp [NonPolarizableAndCovers.fundamentalCoweight, h1, show ¬ (i : ℕ) < k + 1 by omega, hi]

lemma ratio (v : Pl F) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (k : ℕ) (hk : k < N) :
    cc v N * ee v N k / ee v N (k + 1) * NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N (k + 1)) / NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N k) =
      cc v N * α ⟨k, hk⟩ := by
  rw [iwahoriEigenvalue_eq_mul_prod_zpow v α, iwahoriEigenvalue_eq_mul_prod_zpow v α, prod_pow_fundamentalCoweight_succ α k hk]
  have h1 := localHeckeScalar_ne_zero v N k
  have h2 := localHeckeScalar_ne_zero v N (k + 1)
  have h3 := prod_ne α hα (NonPolarizableAndCovers.fundamentalCoweight N k)
  simp only [ee] at h1 h2 ⊢
  field_simp

lemma HP_prod (v : Pl F) {N : ℕ} (β : Fin N → ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N v (Finset.univ.val.map β) = ∏ i, (Polynomial.X - Polynomial.C (cc v N * β i)) := by
  rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]
  exact Finset.prod_map_val _ _

lemma sub_dvd {n m : ℕ} (h : n ≤ m) (f : Fin m → Polynomial ℂ) : (∏ i : Fin n, f (Fin.castLE h i)) ∣ ∏ i, f i := by
  have e : ∏ i : Fin n, f (Fin.castLE h i) = ∏ i ∈ Finset.univ.map (Fin.castLEEmb h), f i := by
    rw [Finset.prod_map]; rfl
  rw [e]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
end WeightedShifting.HeckePolynomialProductDivisibility
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.FrobeniusLimitEigenvalues
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def kap (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) : Fin n → Ql p :=
  fun i => ι.symm (HeckePolynomialProductDivisibility.cc v (2 * n) * HeckePolynomialProductDivisibility.ee v (2 * n) i / HeckePolynomialProductDivisibility.ee v (2 * n) (i + 1))

def fac (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) (uu : Fin (n + 1) → Ql p) : (Ql p)[X] :=
  ∏ i : Fin n, (X - C (kap ι v n i * uu i.succ / uu i.castSucc))

lemma fac_monic (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) (uu : Fin (n + 1) → Ql p) : (fac ι v n uu).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma fac_map (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) (uu : Fin (n + 1) → Ql p) (α : Fin (2 * n) → ℂ)
    (hα : ∀ i, α i ≠ 0) (hu : ∀ k : Fin (n + 1), ι (uu k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k)) :
    (fac ι v n uu).map ι.toRingHom =
      ∏ i : Fin n, (X - C (HeckePolynomialProductDivisibility.cc v (2 * n) * α (Fin.castLE (by omega) i))) := by
  rw [fac, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have hk : (i : ℕ) < 2 * n := by omega
  rw [show (Fin.castLE (by omega) i : Fin (2 * n)) = ⟨i, hk⟩ from Fin.ext rfl, ← HeckePolynomialProductDivisibility.ratio v α hα i hk]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_div₀, map_mul, kap,
    RingEquiv.apply_symm_apply, hu, Fin.val_succ, Fin.val_castSucc]

lemma fam_dvd (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Ql p))
    (uu : Fin (n + 1) → Ql p) (α : Fin (2 * n) → ℂ) (hα : ∀ i, α i ≠ 0)
    (hu : ∀ k : Fin (n + 1), ι (uu k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k))
    (hM : M.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * n) v (Finset.univ.val.map α)) : fac ι v n uu ∣ M.charpoly := by
  rw [← Polynomial.map_dvd_map ι.toRingHom (by exact ι.injective) (fac_monic ι v n uu), hM, fac_map ι v n uu α hα hu,
    HeckePolynomialProductDivisibility.HP_prod]
  exact HeckePolynomialProductDivisibility.sub_dvd _ (fun i => X - C (HeckePolynomialProductDivisibility.cc v (2 * n) * α i))

lemma iwahoriEigenvalue_congr_of_first_half (v : Pl F) {n : ℕ} (α β : Fin (2 * n) → ℂ) (hβ : ∀ i : Fin (2 * n), (i : ℕ) < n → β i = α i)
    (k : Fin (n + 1)) : NonPolarizableAndCovers.refinementEigenvalue v β (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k) := by
  have := k.2
  simp only [NonPolarizableAndCovers.refinementEigenvalue]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [NonPolarizableAndCovers.fundamentalCoweight]
  split_ifs with h
  · rw [hβ i (by omega)]
  · simp

lemma lim_frob (ι : Ql p ≃+* ℂ) (v : Pl F) (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Ql p))
    (hdet : IsUnit M.det) (uu : Fin (n + 1) → Ql p) (α : Fin (2 * n) → ℂ) (hα : ∀ i, α i ≠ 0)
    (hu : ∀ k : Fin (n + 1), ι (uu k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k)) (hd : fac ι v n uu ∣ M.charpoly) :
    ∃ β : Fin (2 * n) → ℂ, (∀ i, β i ≠ 0) ∧
      M.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * n) v (Finset.univ.val.map β) ∧
      ∀ k : Fin (n + 1), ι (uu k) = NonPolarizableAndCovers.refinementEigenvalue v β (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k) := by
  have hd' : (∏ i : Fin n, (X - C (HeckePolynomialProductDivisibility.cc v (2 * n) * α (Fin.castLE (by omega) i)))) ∣
      M.charpoly.map ι.toRingHom := by
    rw [← fac_map ι v n uu α hα hu]; exact Polynomial.map_dvd _ hd
  have hmon : (M.charpoly.map ι.toRingHom).Monic := M.charpoly_monic.map _
  have hdeg : (M.charpoly.map ι.toRingHom).natDegree = 2 * n := by
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h0 : (M.charpoly.map ι.toRingHom).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    intro h
    have h1 := Matrix.det_eq_sign_charpoly_coeff M
    rw [(map_eq_zero_iff _ (by exact ι.injective)).1 h, mul_zero] at h1
    exact hdet.ne_zero h1
  obtain ⟨β, hβ, hH, hβα⟩ := ParameterExtensionRoots.ext_beta (n := n) (m := 2 * n) (by omega) _ (HeckePolynomialProductDivisibility.cc_ne v (2 * n)) α hα _
    hmon hdeg h0 hd'
  exact ⟨β, hβ, by rw [hH, HeckePolynomialProductDivisibility.HP_prod], fun k => by rw [hu k, iwahoriEigenvalue_congr_of_first_half v α β hβα k]⟩
end WeightedShifting.FrobeniusLimitEigenvalues
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.FamilyLimitRenaming
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def rn {n : ℕ} (v : Pl F) (g0 : Gal F) : ℕ ⊕ Fin (n + 1) → (Pl F × ℕ) ⊕ Gal F :=
  Sum.elim (fun j => Sum.inr (g0 ^ j)) fun i => Sum.inl (v, (i : ℕ))

lemma fam_q (ι : Ql p ≃+* ℂ) {E₀ : Fld} {n : ℕ} {S : Finset (Pl F)} {v : Pl F} (y : WeightedShifting.IwahoriRefinedGaloisPoint p ι E₀ n S v)
    (Q : ℕ → MvPolynomial (ℕ ⊕ Fin (n + 1)) (Ql p))
    (hQ : ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (Ql p)) (u : Fin (n + 1) → Ql p), (∀ i, u i ≠ 0) →
      (FrobeniusLimitEigenvalues.fac ι v n u ∣ A.charpoly ↔ ∀ k, MvPolynomial.eval (Sum.elim (fun j => (A ^ j).trace) u) (Q k) = 0))
    (o : UnitarySimilitudeShimura.Over F v) (g : G) (hφ : IsFrob F o.P g⁻¹) (hg : g ∈ Gal F) (k : ℕ) :
    MvPolynomial.eval (fun i => ((Sum.elim (IwahoriEigenvalueEvaluation.eu n (sPlus S v) v y.b y.u) fun h : Gal F => (y.r h).val.trace) i :
      Ql p)) (MvPolynomial.rename (rn v ⟨g, hg⟩) (Q k)) = 0 := by
  rw [rn, IwahoriEigenvalueEvaluation.evT _ _ y.at'.1.1 ⟨g, hg⟩ (Q k)]
  have hu0 : ∀ i, (y.u i : Ql p) ≠ 0 := fun i h =>
    HeckePolynomialProductDivisibility.iwahoriEigenvalue_ne_zero₂ v y.α y.ne i (by rw [← y.refinementEigenvalue i, h, map_zero])
  have hM := y.frob o g⁻¹ hφ
  rw [inv_inv] at hM
  exact (hQ _ _ hu0).1 (FrobeniusLimitEigenvalues.fam_dvd ι v n _ _ y.α y.ne y.refinementEigenvalue hM) k

lemma lim_q (ι : Ql p ≃+* ℂ) {n : ℕ} {S' : Finset (Pl F)} (v : Pl F) (bb : UnitaryTraceFormula.Ix (2 * n) S' → Ol p)
    (uu : Fin (n + 1) → Ol p) {R : Rep (2 * n) (Ol p)} (hR : IsHom (Gal F) R) (g : G) (hg : g ∈ Gal F)
    (Q : ℕ → MvPolynomial (ℕ ⊕ Fin (n + 1)) (Ql p))
    (hQ : ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (Ql p)) (u : Fin (n + 1) → Ql p), (∀ i, u i ≠ 0) →
      (FrobeniusLimitEigenvalues.fac ι v n u ∣ A.charpoly ↔ ∀ k, MvPolynomial.eval (Sum.elim (fun j => (A ^ j).trace) u) (Q k) = 0))
    (hu0 : ∀ i, (uu i : Ql p) ≠ 0)
    (key : ∀ k, MvPolynomial.eval (fun i => ((Sum.elim (IwahoriEigenvalueEvaluation.eu n S' v bb uu) fun h : Gal F => (R h).val.trace) i :
      Ql p)) (MvPolynomial.rename (rn v ⟨g, hg⟩) (Q k)) = 0) :
    FrobeniusLimitEigenvalues.fac ι v n (fun i => (uu i : Ql p)) ∣ (AutomorphyLiftingStatement.gen R g).val.charpoly := by
  refine (hQ _ _ hu0).2 fun k => ?_
  have := key k
  rw [rn, IwahoriEigenvalueEvaluation.evT _ _ hR ⟨g, hg⟩ (Q k)] at this
  exact this
end WeightedShifting.FamilyLimitRenaming
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.IwahoriLimitRankZero
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

lemma rank_zero_unipotent_inertia (ι : Ql p ≃+* ℂ) {E₀ : Fld} {S' : Finset (Pl F)} {lam : Pl F → Multiset ℂ} {b : UnitaryTraceFormula.Ix (2 * 0) S' → Ol p}
    (u : Fin (0 + 1) → Ol p) (α : Fin (2 * 0) → ℂ) (v : Pl F) (hE : UnitaryTraceFormula.IsEv ι lam b)
    (hu : ∀ k : Fin (0 + 1), ι (u k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * 0) k)) :
    ∃ r : Rep (2 * 0) (Ol p), UnitaryTraceFormula.AtS ι E₀ (S' : Set (Pl F)) lam r ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ β : Fin (2 * 0) → ℂ, (∀ i, β i ≠ 0) ∧
        (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * 0) v (Finset.univ.val.map β) ∧
        ∀ k : Fin (0 + 1), ι (u k) = NonPolarizableAndCovers.refinementEigenvalue v β (NonPolarizableAndCovers.fundamentalCoweight (2 * 0) k)) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1) := by
  have : IsEmpty (Fin (2 * 0)) := ⟨fun i => absurd i.2 (by simp)⟩
  obtain ⟨r, hr⟩ := UnitaryTraceFormula.HeckePolynomialLimits.at0 (E₀ := E₀) (S := (S' : Set (Pl F))) (lam := lam) ι
    fun w hw hs => (hE (⟨⟨w, hw, UnitarySimilitudeShimura.Cg.splitE_ne hs⟩, 0⟩)).1
  refine ⟨r, hr, fun o φ hφ => ⟨α, fun i => isEmptyElim i, ?_, hu⟩, fun o s hs => ⟨1, Subsingleton.elim _ _⟩⟩
  rw [Matrix.charpoly_isEmpty, Polynomial.map_one, HeckePolynomialProductDivisibility.HP_prod, Finset.univ_eq_empty, Finset.prod_empty]

theorem iwahoriRefinementLimits_of (hNil : WeightedShifting.UnipotentInertiaStatements.UnipotenceTracePolynomials) (hDiv : WeightedShifting.UnipotentInertiaStatements.CharpolyFactorTracePolynomials) : WeightedShifting.IwahoriRefinementLimits := by
  intro F _ _ p _ ι E₀ n S v lam b u α hB hpS hvS hcv hvp hsp hE hα hu hE' hm
  have hv : v ∈ sPlus S v := Finset.mem_insert_self _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact rank_zero_unipotent_inertia ι u α v hE hu
  have hN : 0 < 2 * n := by omega
  choose J hJ x hx using hm
  obtain ⟨E', fE, hEb, hEu⟩ := hE'
  obtain ⟨R, hR, hss, pq, hFr⟩ := UnitarySimilitudeShimura.Cg.lim_app ι hN
    (fun w _ => w ∉ ((sPlus S v : Finset (Pl F)) : Set (Pl F)) ∧ UnitarySimilitudeShimura.SplitE E₀ w) (IwahoriEigenvalueEvaluation.eu n (sPlus S v) v b u) J
    (fun m j => IwahoriEigenvalueEvaluation.eu n (sPlus S v) v (x m j).b (x m j).u) (fun m j => (x m j).r)
    (UnitaryTraceFormula.HeckePolynomialLimits.dens hB (sPlus S v).finite_toSet) (fun m j => (x m j).at'.1)
    (fun m j w o g => by
      rw [← IwahoriEigenvalueEvaluation.heckePolynomial_eq_at_split_place ι (x m j).u (x m j).ev hv g.1 (UnitarySimilitudeShimura.Cg.splitE_ne g.2)]
      exact (x m j).at'.2.2 w o g.1 g.2)
    (fun m Q h => by
      rw [← IwahoriEigenvalueEvaluation.evU]
      exact hx m _ fun j => by rw [IwahoriEigenvalueEvaluation.evU]; exact h j)
    E' fE (fun w o g => by
      rw [IwahoriEigenvalueEvaluation.eu_eq_extF_of_not_mem b u hv g.1]
      have : w ∉ sPlus S v ∧ cP w ≠ w ∧ 1 < 2 * n + 1 := ⟨g.1, UnitarySimilitudeShimura.Cg.splitE_ne g.2, by omega⟩
      simp only [UnitaryTraceFormula.HeckePolynomialLimits.extendHeckeSystemByZero, dif_pos this]
      exact hEb _)
  refine ⟨R, ⟨hR, hss, fun w o hw hs => ?_⟩, fun o φ hφ => ?_, fun o s hs => ?_⟩
  · rw [IwahoriEigenvalueEvaluation.heckePolynomial_eq_at_split_place ι u hE hv hw (UnitarySimilitudeShimura.Cg.splitE_ne hs)]
    exact hFr w o ⟨hw, hs⟩
  · have hg : φ⁻¹ ∈ Gal F := inv_mem hφ.1
    have hφ' : IsFrob F o.P φ⁻¹⁻¹ := by rw [inv_inv]; exact hφ
    obtain ⟨Q, hQ⟩ := hDiv (Ql p) (2 * n) n (FrobeniusLimitEigenvalues.kap ι v n)
    have hu0 : ∀ i, (u i : Ql p) ≠ 0 := fun i h => HeckePolynomialProductDivisibility.iwahoriEigenvalue_ne_zero₂ v α hα i (by rw [← hu i, h, map_zero])
    exact FrobeniusLimitEigenvalues.lim_frob ι v n _ (Matrix.isUnits_det_units _) (fun k => (u k : Ql p)) α hα hu
      (FamilyLimitRenaming.lim_q ι v b u hR.1 φ⁻¹ hg Q hQ hu0 fun k =>
        pq _ fun m j => FamilyLimitRenaming.fam_q ι (x m j) Q hQ o φ⁻¹ hφ' hg k)
  · have hsG : s ∈ Gal F := (Subgroup.mem_inf.1 hs).2
    obtain ⟨Q, hQ⟩ := hNil (Ql p) (2 * n)
    rw [hQ]
    intro i
    have key := pq (MvPolynomial.rename (fun j => Sum.inr ((⟨s, hsG⟩ : Gal F) ^ j)) (Q i)) (fun m j => by
      have h1 := (hQ (AutomorphyLiftingStatement.gen (x m j).r s).val).1 ((x m j).uni o s hs) i
      rw [MvPolynomial.eval_rename]
      refine (congrArg (fun f => MvPolynomial.eval f (Q i)) (funext fun k => ?_)).trans h1
      simp only [Function.comp_apply, Sum.elim_inr, Subgroup.coe_pow]
      exact (UnitarySimilitudeShimura.Cg.tr_pow (x m j).at'.1.1 hsG k).symm)
    rw [MvPolynomial.eval_rename] at key
    refine (congrArg (fun f => MvPolynomial.eval f (Q i)) (funext fun k => ?_)).trans key
    simp only [Function.comp_apply, Sum.elim_inr, Subgroup.coe_pow]
    exact UnitarySimilitudeShimura.Cg.tr_pow hR.1 hsG k
end WeightedShifting.IwahoriLimitRankZero
end
end
section
namespace WeightedShifting

theorem iwahoriRefinementLimits_holds : IwahoriRefinementLimits := IwahoriLimitRankZero.iwahoriRefinementLimits_of InertiaUnipotentCharpoly.unipotenceTracePolynomials_holds CharpolyDivisibility.charpolyFactorTracePolynomials_holds

end WeightedShifting
end
