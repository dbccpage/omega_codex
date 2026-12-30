import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.ProductMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.SplittingTower
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProduct
namespace WeightMultisetPairs

theorem univ_map_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : α → ℤ) :
    Finset.univ.val.map g = Finset.univ.val.map (g ∘ e.symm) := by
  rw [← Finset.map_univ_equiv e.symm, Finset.map_val, Multiset.map_map]
  rfl


theorem fin_map_range (n : ℕ) (f : Fin n → ℤ) (h : ℕ → ℤ) (hf : ∀ j, f j = h j) :
    (Finset.univ : Finset (Fin n)).val.map f = (Multiset.range n).map h := by
  rw [show f = h ∘ Fin.val from funext hf, ← Multiset.map_map, ← Finset.range_val]
  congr 1
  have h2 : (Finset.univ : Finset (Fin n)).val.map Fin.val = ((Finset.univ : Finset (Fin n)).map Fin.valEmbedding).val := by
    rw [Finset.map_val]; rfl
  rw [h2, Fin.map_valEmbedding_univ]
  rw [Nat.Iio_eq_range]

theorem pair_cases (a b : ℤ) (h : ({a, b} : Multiset ℤ) = {0, 1}) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have hs := congrArg Multiset.sum h
  have hm : a ∈ ({0, 1} : Multiset ℤ) := h ▸ (by simp)
  simp at hs hm
  omega

theorem inner (d : ℕ) (c x a1 b1 : ℤ) (h1 : ({a1, b1} : Multiset ℤ) = {0, 1}) (f : Fin (d + 1) → ℤ)
    (hf : ∀ j, f j = c + (x + (((d - (j : ℕ) : ℕ) : ℤ) * a1 + ((j : ℕ) : ℤ) * b1))) :
    (Finset.univ : Finset (Fin (d + 1))).val.map f = (Multiset.range (d + 1)).map fun v : ℕ => c + x + v := by
  rcases pair_cases a1 b1 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine fin_map_range _ f _ fun j => ?_
    rw [hf j, ha, hb]; ring
  · rw [univ_map_equiv Fin.revPerm]
    refine fin_map_range _ _ _ fun j => ?_
    simp only [Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply, hf, ha, hb, Fin.val_rev]
    have hj := j.isLt
    have : d - (d + 1 - ((j : ℕ) + 1)) = (j : ℕ) := by omega
    rw [this]; ring

end WeightMultisetPairs

open WeightMultisetPairs in
theorem tensorSymPowerWeights_holds : TensorSymPowerWeights := by
  intro N d k e c a b ν hk0 hk1 hν h1
  rw [univ_map_equiv e, univ_map_equiv (piFinTwoEquiv fun t => Fin (k t + 1)), ← Finset.univ_product_univ,
    Finset.product_val]
  simp only [Function.comp_def, Equiv.apply_symm_apply, Fin.sum_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  generalize k 0 = m at hk0 ⊢
  generalize k 1 = n at hk1 ⊢
  subst hk0 hk1 hν
  rw [show (Finset.univ : Finset (Fin (1 + 1))).val = 0 ::ₘ 1 ::ₘ 0 from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.cons_product, Multiset.zero_product, Multiset.map_add,
    Multiset.map_map, Multiset.cons_bind, Multiset.singleton_bind, add_zero]
  rw [inner n c (a 0) _ _ h1 _ (fun j => by simp), inner n c (b 0) _ _ h1 _ (fun j => by simp)]

end DeRhamReciprocity.F.SymmetricPowerProduct
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProduct
namespace WeightPairSwap

theorem pair_or (x y a b : ℤ) (h : ({x, y} : Multiset ℤ) = {a, b}) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hs := congrArg Multiset.sum h
  have hm : x ∈ ({a, b} : Multiset ℤ) := h ▸ (by simp)
  simp at hs hm
  rcases hm with hm | hm
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def swp {s : ℕ} (k : Fin s → ℕ) (P : Fin s → Prop) [DecidablePred P] : (∀ t, Fin (k t + 1)) ≃ ∀ t, Fin (k t + 1) :=
  Equiv.piCongrRight fun t => if P t then Fin.revPerm else Equiv.refl _

theorem term_eq (n : ℕ) (z : Fin (n + 1)) (x y a b : ℤ) (h : (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (w : Fin (n + 1)) (hw : w = if (x = a ∧ y = b) then z else Fin.rev z) :
    (((n - (z : ℕ) : ℕ) : ℤ) * x + ((z : ℕ) : ℤ) * y) = ((n : ℤ) - (w : ℕ)) * a + ((w : ℕ) : ℤ) * b := by
  have hz : (z : ℕ) ≤ n := Nat.lt_succ_iff.mp z.isLt
  by_cases hp : x = a ∧ y = b
  · rw [if_pos hp] at hw
    subst hw
    rw [hp.1, hp.2, Nat.cast_sub hz]
  · rw [if_neg hp] at hw
    have h2 : x = b ∧ y = a := h.resolve_left hp
    subst hw
    rw [h2.1, h2.2, Fin.val_rev, show n + 1 - ((z : ℕ) + 1) = n - (z : ℕ) by omega, Nat.cast_sub hz]
    ring

end WeightPairSwap

open WeightMultisetPairs WeightPairSwap in
open scoped Classical in
theorem symPowerProductWeights_holds : SymPowerProductWeights := by
  intro s D k e c a b x y h
  have hc : ∀ t, (x t = a t ∧ y t = b t) ∨ (x t = b t ∧ y t = a t) := fun t => pair_or _ _ _ _ (h t)
  let σ := swp k fun t => ¬(x t = a t ∧ y t = b t)
  rw [univ_map_equiv e, univ_map_equiv σ.symm (fun z : ∀ t, Fin (k t + 1) =>
      c + ∑ t, (((k t : ℤ) - (z t : ℕ)) * a t + ((z t : ℕ) : ℤ) * b t))]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => term_eq (k t) (z t) (x t) (y t) (a t) (b t) (hc t) _ ?_
  simp only [σ, swp, Equiv.piCongrRight_apply]
  by_cases hp : x t = a t ∧ y t = b t
  · simp [hp]
  · rw [Pi.map_apply, if_pos hp, if_neg hp]
    rfl

end DeRhamReciprocity.F.SymmetricPowerProduct
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def CurveTowerHypotheses {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] {I : Type}
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
  (P₀ : Ideal Zb) (W : WeierstrassCurve Qb) : Prop :=
  Fd L ∧ ContainsTwoPRootsOfUnity p L ∧ Fd M ∧ GalOver L M ∧ GalOver (kp L) M ∧ FieldTower₃ L M ∧ IsCosetRepresentativeSystem L M σ ∧ p ∉ B₀ ∧
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) ∧
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) ∧
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) ∧
  IsSplitPlaceSetAwayFromEll p M Un ∧ (∀ P ∈ Un, ¬ Off B₀ P) ∧ (∀ t, Disjoint Un (U t)) ∧
  an ≠ bn ∧ (∀ j, an j + bn j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) ∧ IsAvoidField L Z ∧ M ≤ Z ∧
  P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Off B₀ P₀ ∧ Dec P₀ ≤ Gal M ∧ (∀ x ∈ Gal L, ∀ t, Unram M P₀ (cjR x (Y t))) ∧
  HasPrescribedReduction p M B₀ Un P₀ W

def IsAdmissibleCurveTower (p : ℕ) [Fact p.Prime] (L M Z : Fld) (B₀ : Finset ℕ) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
    (L₁ : Fld) : Prop :=
  FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁ : Fld) ∧ FieldTower₃ L₁ (M ⊔ L₁ : Fld) ∧
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L₁ P) ∧
  IsSplitPlaceSetAwayFromEll p (M ⊔ L₁ : Fld) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁ : Fld) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧ Fd (M ⊔ L₁ : Fld)

def TmZ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) (E : Rep 2 (Ol p)) : Prop :=
  ∃ e, ∃ ρ : Rep 2 ℤ_[p], EllipticTateModule.Tate (kp M) W e ρ ∧ E = EllipticTateModule.du ρ

def ExistsAdmissibleTower : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
  (P₀ : Ideal Zb) (W : WeierstrassCurve Qb) (N : Fld), CurveTowerHypotheses ι L M Z σ B₀ U w a b Y πY Un an bn P₀ W → FiniteDimensional ℚ N → GalOver M N →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)), IsAdmissibleCurveTower p L M Z B₀ Un an bn L₁ ∧ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld) ≤ Gal N ∧ ∀ P ∈ Un, Ine P ⊓ Gal (M ⊔ L₁ : Fld) ≤ Gal N

def TateModuleLocalFacts : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
  (P₀ : Ideal Zb) (W : WeierstrassCurve Qb), CurveTowerHypotheses ι L M Z σ B₀ U w a b Y πY Un an bn P₀ W → ∃ (E : Rep 2 (Ol p)) (N : Fld), TmZ p M W E ∧ FiniteDimensional ℚ N ∧ GalOver M N ∧
  ∀ (L₁ : Fld) [NumberField (M ⊔ L₁ : Fld)], IsAdmissibleCurveTower p L M Z B₀ Un an bn L₁ → Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld) ≤ Gal N → (∀ P ∈ Un, Ine P ⊓ Gal (M ⊔ L₁ : Fld) ≤ Gal N) →
    (∀ P ∈ Un, InertiaImageInfinite (M ⊔ L₁ : Fld) P E) ∧ InertiaImageInfinite (M ⊔ L₁ : Fld) P₀ E ∧ (∀ x ∈ Gal L, x ∉ Gal M → Unram (M ⊔ L₁ : Fld) P₀ (cjR x E)) ∧
    (∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0) ∧ (∀ P ∈ Un, ∀ g ∈ Ine P ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0)

def TateModuleBigPolarisedWeilPairing : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
  (P₀ : Ideal Zb) (W : WeierstrassCurve Qb), CurveTowerHypotheses ι L M Z σ B₀ U w a b Y πY Un an bn P₀ W → ∀ E : Rep 2 (Ol p), TmZ p M W E → ∀ (L₁ : Fld) [NumberField (M ⊔ L₁ : Fld)], IsAdmissibleCurveTower p L M Z B₀ Un an bn L₁ →
  StrIrr (M ⊔ L₁ : Fld) E ∧ HasBigAdjointImage (M ⊔ L₁ : Fld) E ∧ IsSymmetricallyPolarised (M ⊔ L₁ : Fld) 1 E

def TateModuleAutomorphyOverTower : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ)
  (P₀ : Ideal Zb) (W : WeierstrassCurve Qb), CurveTowerHypotheses ι L M Z σ B₀ U w a b Y πY Un an bn P₀ W → ∀ E : Rep 2 (Ol p), TmZ p M W E → ∀ (L₁ : Fld) [NumberField (M ⊔ L₁ : Fld)], IsAdmissibleCurveTower p L M Z B₀ Un an bn L₁ →
  (∀ P ∈ Un, ∀ g ∈ Ine P ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0) → ∃ (μ : HodgeTateWeightFamily p) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)), Aut (M ⊔ L₁ : Fld) ι (AutomorphyLifting.E.hf 2) μ E πE ∧ (∀ P ∈ Un, HasIwahoriFixedVector πE P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ Un → Sph πE P

namespace CurveTowerAssembly

theorem galLe {M K : Fld} (h : M ≤ K) : Gal K ≤ Gal M := IntermediateField.fixingSubgroup_antitone h

theorem towerForCurveSplit_of (h₁ : ExistsAdmissibleTower) (h₂ : TateModuleLocalFacts) (h₃ : TateModuleBigPolarisedWeilPairing) (h₄ : TateModuleAutomorphyOverTower) : TowerForCurveSplit := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn P₀ W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hW
  have hH : CurveTowerHypotheses ι L M Z σ B₀ U w a b Y πY Un an bn P₀ W := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, hW⟩
  obtain ⟨E, N, hE, hN, hGN, hloc⟩ := h₂ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W hH
  obtain ⟨L₁, iK, hA, hI, hIU⟩ := h₁ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W N hH hN hGN
  obtain ⟨l1, l2, l3, l4, l5⟩ := hloc L₁ hA hI hIU
  obtain ⟨g1, g2, g3⟩ := h₃ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W hH E hE L₁ hA
  obtain ⟨μ, πE, u1, u2, u3⟩ := h₄ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W hH E hE L₁ hA l5
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hA
  have hMK : M ≤ (M ⊔ L₁ : Fld) := le_sup_left
  have hY : ∀ x ∈ Gal L, ∀ t, Unram (M ⊔ L₁ : Fld) P₀ (cjR x (Y t)) :=
    fun x hx t g hg => h24 x hx t g ⟨hg.1, galLe hMK hg.2⟩
  refine ⟨L₁, iK, μ, E, πE, a1, a2, a3, a4, a5, a6, a7, a8, ?_, ⟨h20, h21, h22, l2, l3, hY⟩, l4⟩
  exact { fd := a9, galoisOver := h4, mle := hMK, aut := u1, stronglyIrreducible := g1, big := g2, pol := g3, nz := l1, iwahoriAtPrimes := u2,
          sph := u3, priv := ⟨P₀, h20, h21, h22, l2, l3, hY⟩, old := fun t => ⟨(h10 t).aut.att.1, (h10 t).big⟩ }

end CurveTowerAssembly

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements

def TateModuleShapePairing : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb), Fd M → EllipticTateModule.IsEllipticCurveOver (kp M) W →
  ∃ E : Rep 2 (Ol p), TmZ p M W E ∧ IsRep (Gal (kp M)) E ∧ IsSymmetricallyPolarised M 1 E ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ((∃ a, EllipticTateModule.GoodAt (kp M) W P a) → Unram (kp M) P E) ∧
    (¬ TotallyRealModularity.IsJIntegralAt W P → InertiaImageInfinite M P E ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ g ∈ Ine P ⊓ Gal M ⊓ Gal N, ((gen E g).val - 1) ^ 2 = 0)
def TateModuleStronglyIrreducible : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) (E : Rep 2 (Ol p)) (P₀ : Ideal Zb) (N : Fld),
  Fd M → EllipticTateModule.IsEllipticCurveOver (kp M) W → TmZ p M W E → IsRep (Gal (kp M)) E →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a, EllipticTateModule.GoodAt (kp M) W P a ∧ ¬ (p : ℤ) ∣ a) →
  InertiaImageInfinite M P₀ E → FiniteDimensional ℚ N → (∀ g ∈ Ine P₀ ⊓ Gal M ⊓ Gal N, ((gen E g).val - 1) ^ 2 = 0) → StrIrr M E
def BigOfStronglyIrreducibleUnipotent : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (E : Rep 2 (Ol p)) (P₀ : Ideal Zb) (N : Fld), Fd K → IsRep (Gal K) E →
  StrIrr K E → InertiaImageInfinite K P₀ E → FiniteDimensional ℚ N → (∀ g ∈ Ine P₀ ⊓ Gal K ⊓ Gal N, ((gen E g).val - 1) ^ 2 = 0) → HasBigAdjointImage K E
def CurveModularityBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (W : WeierstrassCurve Qb)
  (E : Rep 2 (Ol p)), Fd M → EllipticTateModule.IsEllipticCurveOver (kp M) W → TmZ p M W E → IsRep (Gal (kp M)) E → IsSymmetricallyPolarised M 1 E → Irr (Gal M) (gen E) →
  ∃ π : Cusp M (Fin 2), Aut M ι (AutomorphyLifting.E.hf 2) (fun _ => {0, 1}) E π ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∃ a, EllipticTateModule.GoodAt (kp M) W P a) → Sph π P
def TowerSmallDecompositionGroups : Prop := PolarisedDeformation.K.Fl → ∀ (L M Z N : Fld) (B : Finset ℕ), Fd L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M →
  IsAvoidField L Z → FiniteDimensional ℚ N → ∃ L₁ : Fld, FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ Fd (M ⊔ L₁) ∧ FieldTower₃ M (M ⊔ L₁) ∧
    FieldTower₃ L₁ (M ⊔ L₁) ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc L₁ P ≤ Gal N
def CurveTowerImplication : Prop := PolarisedDeformation.K.Fl → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.E.At → BcX → JointDensityDichotomy → JointDensityByDimension → TateModuleShapePairing → TateModuleStronglyIrreducible → BigOfStronglyIrreducibleUnipotent → CurveModularityBaseChange → TowerSmallDecompositionGroups → TowerForCurveSplit
end DeRhamReciprocity.F.TateModuleStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TateLineCharacters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements

structure StableLineData (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) (E : Rep 2 (Ol p))
    (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) : Prop where
  fd : Fd M
  ovr : EllipticTateModule.IsEllipticCurveOver (kp M) W
  tm : TmZ p M W E
  rep : IsRep (Gal (kp M)) E
  ord : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a, EllipticTateModule.GoodAt (kp M) W P a ∧ ¬ (p : ℤ) ∣ a
  ne : v ≠ 0
  eig : ∀ g ∈ Gal (kp M), (gen E g).val *ᵥ v = (χ g : Ql p) • v

def ChrEps : Prop := RegularReciprocity.Hodge → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.GoodReductionBasics → EllipticTateModule.T.TateDeterminantCyclotomic → EllipticTateModule.T.OrdinaryUnramifiedQuotient →
  ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) (E : Rep 2 (Ol p)) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), StableLineData p M W E v χ →
  ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧ kp M ≤ N ∧ ∀ g ∈ Gal N, (χ g : Ql p) = DworkFamily.St.eps p g ^ a

def CyclotomicPowerNotLineCharacter : Prop := EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.GoodReductionBasics → EllipticTateModule.T.TateDeterminantCyclotomic →
  ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) (E : Rep 2 (Ol p)) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), StableLineData p M W E v χ → ∀ (a : ℤ) (N : Fld), FiniteDimensional ℚ N → kp M ≤ N →
  (∀ g ∈ Gal N, (χ g : Ql p) = DworkFamily.St.eps p g ^ a) → False

end DeRhamReciprocity.F.TateLineCharacters
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.LineAndCharacterExtraction

theorem line_of {K : Type*} [Field K] (V : Submodule K (Fin 2 → K)) (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ w ∈ V, ∃ c : K, c • v = w := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).1 h0
  have hlt : Module.finrank K V < 2 := by
    have := Submodule.finrank_lt (s := V) h1
    simpa using this
  have hpos : 0 < Module.finrank K V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, hv⟩, fun e => hv0 (congrArg Subtype.val e)⟩
  have h1' : Module.finrank K V = 1 := by omega
  have key := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : V) (fun e => hv0 (congrArg Subtype.val e))).1 h1'
  refine ⟨v, hv, hv0, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := key ⟨w, hw⟩
  exact ⟨c, congrArg Subtype.val hc⟩

theorem char_of {p : ℕ} [Fact p.Prime] {H : Subgroup G} (r : Rep 2 (Ql p)) (V : Submodule (Ql p) (Fin 2 → Ql p))
    (hV : ∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ), v ≠ 0 ∧ ∀ g ∈ H, (r g).val *ᵥ v = (χ g : Ql p) • v := by
  obtain ⟨v, hv, hv0, hsp⟩ := line_of V h0 h1
  have hex : ∀ g, ∃ c : Ql p, g ∈ H → (r g).val *ᵥ v = c • v := by
    intro g
    by_cases hg : g ∈ H
    · obtain ⟨c, hc⟩ := hsp _ (hV g hg v hv)
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h => absurd h hg⟩
  let c : G → Ql p := fun g => Classical.choose (hex g)
  have hc : ∀ g ∈ H, (r g).val *ᵥ v = c g • v := fun g hg => Classical.choose_spec (hex g) hg
  have hne : ∀ g ∈ H, c g ≠ 0 := by
    intro g hg e
    have h2 := hc g hg
    rw [e, zero_smul] at h2
    apply hv0
    have : (r g)⁻¹.val *ᵥ ((r g).val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, h2, Matrix.mulVec_zero]
  refine ⟨v, fun g => if h : c g = 0 then 1 else Units.mk0 (c g) h, hv0, fun g hg => ?_⟩
  show _ = ((if h : c g = 0 then 1 else Units.mk0 (c g) h : (Ql p)ˣ) : Ql p) • v
  rw [dif_neg (hne g hg), Units.val_mk0]
  exact hc g hg

end DeRhamReciprocity.F.LineAndCharacterExtraction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.TateModuleStatements

def EllipticCurveModularWeightTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField (kp M)] (W : WeierstrassCurve Qb)
  (E : Rep 2 (Ol p)), Fd M → EllipticTateModule.IsEllipticCurveOver (kp M) W → TmZ p M W E → ∃ π : Cusp (kp M) (Fin 2), π.Unitary ∧
    AutomorphyLifting.E.IsAttachedHalfExponent π ι 1 E ∧ (∀ φ : Qb →+* ℂ, π.inf (rsC (kp M) φ) = {1 / 2, -1 / 2}) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∃ a, EllipticTateModule.GoodAt (kp M) W P a) → Sph π P

def TateModuleTracePolarisation : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (E : Rep 2 (Ol p)), Fd M → IsHom (Gal M) E → IsSymmetricallyPolarised M 1 E →
  IsPolarisedOnTraces M 1 E

def TrE : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M]
  [NumberField (kp M)] (E : Rep 2 (Ol p)) (π : Cusp (kp M) (Fin 2)), Fd M → IsRep (Gal (kp M)) E → π.Unitary →
  AutomorphyLifting.E.IsAttachedHalfExponent π ι 1 E → (∀ φ : Qb →+* ℂ, π.inf (rsC (kp M) φ) = {1 / 2, -1 / 2}) → Irr (Gal M) (gen E) →
  IsPolarisedOnTraces M 1 E → ∃ π' : Cusp M (Fin 2), Aut M ι (AutomorphyLifting.E.hf 2) (fun _ => {0, 1}) E π' ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P

namespace CurveModularityPolarisation

theorem numberField_maxRealSubfield (M : Fld) (hM : Fd M) : NumberField (kp M) :=
  { to_charZero := inferInstance, to_finiteDimensional := hM.1.tr.1 }

end CurveModularityPolarisation

theorem curveModularityBaseChange_of (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (h1 : EllipticCurveModularWeightTwo) (h2 : TateModuleTracePolarisation) (h3 : TrE) : CurveModularityBaseChange := by
  intro p _ ι M _ W E hM hO hT hR hS hI
  haveI := CurveModularityPolarisation.numberField_maxRealSubfield M hM
  obtain ⟨π, hu, hat, hinf, hsph⟩ := h1 p ι M W E hM hO hT
  obtain ⟨π', h', hs⟩ := h3 hW hG hA p ι M E π hM hR hu hat hinf hI (h2 p M E hM (fun a ha b hb => hR.1 a (CurveTowerAssembly.galLe inf_le_left ha) b
    (CurveTowerAssembly.galLe inf_le_left hb)) hS)
  exact ⟨π', h', fun P hP hg => hs P hP (hsph P hP hg)⟩

end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.AutomorphyTransferEquivalence

namespace RankTwoRegularWeights

theorem wt_of {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] (s : RegularReciprocity.W0.C K)
    (h : ∀ j : Qb →+* Ql p, RegularReciprocity.W0.inf s (ι.toRingHom.comp j) = {1 / 2, -1 / 2}) :
    RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {s} 1 (fun _ => ({0, 1} : Multiset ℤ)) := by
  intro j
  rw [infinityType_singleton, h j]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  norm_num

theorem isRegularHodgeTate_zero_one {p : ℕ} [Fact p.Prime] : DworkFamily.IsRegularHodgeTate 2 (fun _ : Qb →+* Ql p => ({0, 1} : Multiset ℤ)) := by
  intro j
  refine ⟨?_, rfl⟩
  simp

end RankTwoRegularWeights

theorem trE_holds : TrE := by
  intro hW hG hA p _ ι M _ _ E π hM hR hu hat hinf hI hPT
  have hKL : kp M ≤ M := inf_le_left
  have hNK : RegularReciprocity.Nice (kp M) := ⟨inferInstance, Or.inl hM.1.tr.2⟩
  have hNL := nice_of hG p M hM
  have hb := (hA hW.laws p 2 ι (kp M) hNK).2 π two_pos hu
  obtain ⟨hrep, hun, hmt⟩ := (hb.2.2.2.2 1 E).1 hat
  have hwt : RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π two_pos hu} 1 (fun _ => ({0, 1} : Multiset ℤ)) :=
    RankTwoRegularWeights.wt_of ι _ fun j => by rw [← hb.2.2.1, hinf]
  have hsph : ∀ P, Sph π P → RegularReciprocity.World.isobaricSpherical (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π two_pos hu} P := by
    intro P hP s hs
    rw [Multiset.mem_singleton] at hs
    subst hs
    exact (hb.2.1 P).1 hP
  obtain ⟨A', hbc⟩ := hW.laws.bc (kp M) M hNK hNL hKL {RegularReciprocity.ofUnitaryCuspForm π two_pos hu}
  have hgK := (hG p 2 (kp M) inferInstance).1 E
  have hgL := (hG p 2 M inferInstance).1 E
  have hrepK' := hgK.1.1 hrep
  have hunK' := hgK.2.1.1 hun
  have hm := (hW.calc'.m (kp M) hNK p ι 2 _ 1 (gen E) hrepK' hunK').2 hmt
  have hmt' := (hm.2.2.2.1 M A' hNL hKL).1 hbc
  have hres := (hW.basic.ops p 2 (kp M) (gen E) inferInstance hrepK').2.2.2.2.2 M inferInstance hKL
  have hrepL := hgL.1.2 hres.1
  have hunL := hgL.2.1.2 (hres.2.2.2.1 hunK')
  have hpolL : RegularReciprocity.PolTr M ι 1 1 (gen E) := (hgL.2.2.2.2.2.2.2.1 ι 1 hM hrepL).1 hPT
  have hwt' : RegularReciprocity.World.WtI ι A' 1 (fun _ => ({0, 1} : Multiset ℤ)) := fun j =>
    (hW.laws.baseChangeInput (kp M) M hNK hNL hKL _ A' hbc _).trans (hwt j)
  obtain ⟨π', h', hs⟩ := back hW hG hA ι M 1 _ E A' two_pos hM hwt' RankTwoRegularWeights.isRegularHodgeTate_zero_one hrepL hunL hI hpolL hmt'
  exact ⟨π', h', fun P hP hsp => hs P (hW.laws.bcx (kp M) M hNK hNL hKL _ A' hbc P hP (hsph P hsp)).1⟩

end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

namespace PairingTraceConjugation

theorem tr_of_pair {K : Type} [Field K] {A A' B J : Matrix (Fin 2) (Fin 2) K} {e : K} (hA : A * A' = 1)
    (hJ : J.det ≠ 0) (h : e • (Aᵀ * J * B) = J) : e * B.trace = A'.trace := by
  have h1 : A'ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hA, Matrix.transpose_one]
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have h2 : J * (e • B) = A'ᵀ * J := by
    calc J * (e • B) = A'ᵀ * Aᵀ * (J * (e • B)) := by rw [h1, Matrix.one_mul]
      _ = A'ᵀ * (e • (Aᵀ * J * B)) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = A'ᵀ * J := by rw [h]
  have h3 : e • B = J⁻¹ * (A'ᵀ * J) := by
    rw [← h2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hu, Matrix.one_mul]
  have h4 := congrArg Matrix.trace h3
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hu, Matrix.mul_one,
    Matrix.trace_transpose] at h4
  simpa using h4

theorem eps_mul' (p : ℕ) [Fact p.Prime] (g h : G) : eps p (g * h) = eps p g * eps p h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem gen_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {E : Rep 2 (Ol p)} (hE : IsHom H E) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : gen E (a * b) = gen E a * gen E b := by
  simp only [AutomorphyLiftingStatement.gen, hE a ha b hb, map_mul]

theorem gen_one {p : ℕ} [Fact p.Prime] {H : Subgroup G} {E : Rep 2 (Ol p)} (hE : IsHom H E) : gen E 1 = 1 := by
  have := gen_mul hE H.one_mem H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem gen_inv {p : ℕ} [Fact p.Prime] {H : Subgroup G} {E : Rep 2 (Ol p)} (hE : IsHom H E) {a : G}
    (ha : a ∈ H) : gen E a⁻¹ = (gen E a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gen_mul hE (inv_mem ha) ha, inv_mul_cancel, gen_one hE]

theorem conj_sq {c : G} {φ : Qb →+* ℂ} (hc : ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) : c * c = 1 := by
  ext x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hc, hc, RingHomCompTriple.comp_apply, RingHom.id_apply, AlgEquiv.one_apply]

theorem eps_one' (p : ℕ) [Fact p.Prime] : eps p 1 = 1 := by
  have := eps_mul' p 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (AutomorphyLiftingStatement.eps_ne _)).1 this.symm

theorem tr_conj {p : ℕ} [Fact p.Prime] (u X : GL (Fin 2) (Ql p)) : (u * X * u⁻¹).val.trace = X.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end PairingTraceConjugation

open PairingTraceConjugation in
theorem tateModuleTracePolarisation_holds : TateModuleTracePolarisation := by
  intro p _ M E hM hH hS s hs hs' g hg
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcc : GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  have hc1 : c ∈ Gal (kp M) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) :=
      (IntermediateField.mem_inf.1 hx).2
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure hcc)
  have hc2 : c ∉ Gal M := hM.1.cx c hcc
  have hh : c⁻¹ * s ∈ Gal M := hM.1.two _ (inv_mem hc1) _ hs (fun h => hc2 (inv_mem_iff.1 h)) hs'
  have hg' : c⁻¹ * s * g * (c⁻¹ * s)⁻¹ ∈ Gal M := mul_mem (mul_mem hh hg) (inv_mem hh)
  have hsg : s * g * s⁻¹ = c * (c⁻¹ * s * g * (c⁻¹ * s)⁻¹) * c := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, conj_sq hc, mul_one]
  obtain ⟨J, -, hJd, hJ⟩ := hS c ⟨φ, hc⟩
  have key : eps p (c⁻¹ * s * g * (c⁻¹ * s)⁻¹) • ((gen E (c⁻¹ * s * g * (c⁻¹ * s)⁻¹)).valᵀ * J *
      (gen E (c * (c⁻¹ * s * g * (c⁻¹ * s)⁻¹) * c)).val) = J := by
    simpa using hJ _ hg'
  have ht := tr_of_pair (Units.mul_inv _) hJd key
  have he : eps p (c⁻¹ * s * g * (c⁻¹ * s)⁻¹) = eps p g := by
    have h1 : eps p (c⁻¹ * s) * eps p (c⁻¹ * s)⁻¹ = 1 := by rw [← eps_mul', mul_inv_cancel, eps_one']
    rw [eps_mul', eps_mul']
    linear_combination (eps p g) * h1
  rw [zpow_one, hsg, ← he, ht, ← gen_inv hH hg', show (c⁻¹ * s * g * (c⁻¹ * s)⁻¹)⁻¹ =
    (c⁻¹ * s) * g⁻¹ * (c⁻¹ * s)⁻¹ by group, gen_mul hH (mul_mem hh (inv_mem hg)) (inv_mem hh),
    gen_mul hH hh (inv_mem hg), gen_inv hH hh, tr_conj]

end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

open scoped Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
namespace FrobeniusPolynomialSquares

theorem sq_half (q : ℕ) : ((q : ℂ) ^ (((1 : ℤ) : ℂ) / 2)) = ((√(q : ℝ) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem sq_sq (q : ℕ) : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem frob_poly (a : ℤ) (q : ℕ) (hq : q ≠ 0) :
    ((((X ^ 2 - C ((a : ℂ) / (√(q : ℝ) : ℝ)) * X + 1 : ℂ[X]).roots).map
      fun α : ℂ => X - C ((q : ℂ) ^ (((1 : ℤ) : ℂ) / 2) * α)).prod) = X ^ 2 - C (a : ℂ) * X + C (q : ℂ) := by
  set b : ℂ := (a : ℂ) / (√(q : ℝ) : ℝ) with hb
  set c : ℂ := ((√(q : ℝ) : ℝ) : ℂ) with hc
  rw [sq_half]
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hq)).ne'
  have hmon : (X ^ 2 - C b * X + 1 : ℂ[X]).Monic := by
    have : (X ^ 2 - C b * X + 1 : ℂ[X]) = X ^ 2 + (C (-b) * X + C 1) := by simp [sub_eq_add_neg]; ring
    rw [this]
    exact (monic_X_pow 2).add_of_left (degree_linear_lt.trans_le (by simp))
  have hdeg : (X ^ 2 - C b * X + 1 : ℂ[X]).natDegree = 2 := by
    have : (X ^ 2 - C b * X + 1 : ℂ[X]) = C 1 * X ^ 2 + C (-b) * X + C 1 := by simp [sub_eq_add_neg]
    rw [this]; exact natDegree_quadratic one_ne_zero
  have hcard : (X ^ 2 - C b * X + 1 : ℂ[X]).roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  obtain ⟨α, β, hr⟩ := Multiset.card_eq_two.1 hcard
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  rw [hr] at hprod ⊢
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at hprod ⊢
  have key : (X ^ 2 - C b * X + 1 : ℂ[X]) = X ^ 2 - C (α + β) * X + C (α * β) := by
    rw [← hprod]; simp only [map_add, map_mul]; ring
  have h1 := congrArg (fun f : ℂ[X] => f.coeff 1) key
  have h0 := congrArg (fun f : ℂ[X] => f.coeff 0) key
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at h1 h0
  norm_num at h1 h0
  have ha : (a : ℂ) = c * (α + β) := by
    have e : α + β = a / c := by rw [← hb]; linear_combination h1
    rw [e]; field_simp
  have hq' : (q : ℂ) = c ^ 2 * (α * β) := by rw [← h0, mul_one, hc, sq_sq]
  rw [ha, hq']
  simp only [map_mul, map_add, map_pow]
  ring

end FrobeniusPolynomialSquares
end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace TowerSplitAtPrescribedPlaces

theorem atB (hFl : PolarisedDeformation.K.Fl) (B : Finset ℕ) {K₀ X Nf : Fld} (hK : Fd K₀) (hX : IsAvoidField K₀ X)
    (hN : FiniteDimensional ℚ Nf) (hNml : IsGaloisOverRat₂ Nf) :
    ∃ L', FieldTower₃ K₀ L' ∧ Fd L' ∧ LinearlyDisjointFromGalois K₀ L' X ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl L' P ∧ AutomorphyLiftingStatement.loc L' P ≤ Gal Nf := by
  have hF : FiniteDimensional ℚ (kp K₀) := hK.1.tr.1
  obtain ⟨T, -, hT, -, hout⟩ := hFl.2.2.1 {P | P.IsMaximal ∧ ¬ Off B P} (kp K₀) B ∅ hF
    (fun P hP => hP) ⟨fun P hP => by simp at hP, fun P hP => by simp at hP⟩ (fun P hP => by simp at hP)
  obtain ⟨L', hTw, hFd, -, hD, hS⟩ := hFl.1 K₀ X T (fun _ => Nf) hK hX.fin hX.gal hT
    (fun P _ => ⟨hN, fun g _ h hh => hNml g h (Subgroup.mem_inf.1 hh).2⟩)
  refine ⟨L', hTw, hFd, hD, fun P hP hp => ?_⟩
  have ho := hout P ⟨hP, hp⟩
  unfold GreenbergWilesCohomology.Out at ho
  simp only [not_forall, not_not] at ho
  obtain ⟨P', hP', g, hg, rfl⟩ := ho
  refine ⟨(hS P' hP' g hg).1, fun y hy => ?_⟩
  have h1 := ((hS P' hP' g hg).2 (g⁻¹ * y * g)).1 (by simpa [mul_assoc] using hy)
  have h2 := hNml g _ (Subgroup.mem_inf.1 h1).2
  simpa [mul_assoc] using h2

end TowerSplitAtPrescribedPlaces

end DeRhamReciprocity.F.TateModuleStatements

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def IwahoriSolubleBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb) (m : ℕ), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P →
  ∃ (L : Fld) (_ : NumberField L) (πL : Cusp L (Fin 2)), K ≤ L ∧ Fd L ∧ IsUnitaryConjSelfDual πL ∧ πL.IsRegularAlgebraic ∧
    AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) ∧ Spl L P ∧ HasIwahoriFixedVector πL P ∧
    Ine P ⊓ Gal K ≤ Gal L ∧ GaloisComparison.qq L P ≡ 1 [MOD p ^ m]

def IwahoriHeckeInterpolation : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ b : ℕ, ∀ (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L]
  (πL : Cusp L (Fin 2)) (r : Rep 2 (Ol p)) (P : Ideal Zb) (k : ℕ), Fd L → IsUnitaryConjSelfDual πL → πL.IsRegularAlgebraic →
  AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) → P.IsMaximal → Spl L P → (p : Zb) ∉ P → HasIwahoriFixedVector πL P →
  GaloisComparison.qq L P ≡ 1 [MOD p ^ (k + b)] → ∀ g ∈ Ine P ⊓ Gal L,
    (r g).val.trace - 2 ∈ Ideal.span {((p : Ol p) ^ k)} ∧ (r g).val.det - 1 ∈ Ideal.span {((p : Ol p) ^ k)}

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
