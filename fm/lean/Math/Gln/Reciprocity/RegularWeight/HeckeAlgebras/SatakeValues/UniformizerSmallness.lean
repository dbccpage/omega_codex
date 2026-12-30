import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical TensorProduct

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformizerNormLtOne
open T UnitTorsionStatements SmallGenerators InflationFiniteness
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
def cWp (Φ : PowerSeriesCellFamily Z o) : ∀ n, IxU Rank.r → MvPolynomial (IxG F.Lc.V Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :=
  fun n a => MvPolynomial.monomial (monomialImages F.v₀ o a) (Φ.𝒳₂.s n (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)))

theorem zU_eq_ptU (Φ : PowerSeriesCellFamily Z o) : Φ.pointOnThirdRing = ptU Z.ζ Φ.aug Z.ρW (cWp Φ) := rfl

theorem con_pi [IsDiscreteValuationRing (OE E)] (hZ : Z.Ok) (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (x : OE E) :
    (Φ.pointOnThirdRing.comp (piPolynomialInclusion (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) (PS E 2))) (Z.Pkt.𝒟.al (IxU Rank.r) x) = x := by
  have e1 : Z.Pkt.𝒟.al (IxU Rank.r) x = cR _ (fun n => algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) x) := by
    funext n
    show MvPolynomial.C (Z.Pkt.𝒟.s n x) = MvPolynomial.C _
    rw [hΦ.ext.1.s₀]
  have e2 : Z.Pk₂.𝒟.al (IxG F.Lc.V Rank.r) x = cR _ (fun n => algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) x) := by
    funext n
    show MvPolynomial.C (Z.Pk₂.𝒟.s n x) = MvPolynomial.C _
    rw [hΦ.ex₂.1.s₀]
  rw [RingHom.comp_apply, e1, zU_eq_ptU, pointHom_polyInl_const]
  simp only [AlgHom.commutes]
  rw [← e2]
  exact hZ.con x

theorem constant_uniformizer_eq (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) :
    Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.C F.ϖ) =
      piPolynomialInclusion (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) (PS E 2) (Z.Pkt.𝒟.al (IxU Rank.r) F.ϖ) := by
  funext n
  show MvPolynomial.C (Φ.𝒳t.s n (MvPowerSeries.C F.ϖ)) =
    MvPolynomial.map (TensorExtensionRing.inl _ _ _) (MvPolynomial.C (Z.Pkt.𝒟.s n F.ϖ))
  rw [MvPolynomial.map_C, hΦ.ext.1.s₁ n, hΦ.ext.1.s₀ n]
  congr 1
  have hc : (MvPowerSeries.C F.ϖ : PS E 2) = algebraMap (OE E) (PS E 2) F.ϖ := rfl
  show (Algebra.TensorProduct.includeRight : PS E 2 →ₐ[OE E] _) (MvPowerSeries.C F.ϖ) = _
  rw [hc, AlgHom.commutes]
  rfl
end
end UniformizerNormLtOne

theorem SmallGenerators.uniformizerSmall_holds : SmallGenerators.UniformizerSmall := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j z' hz hs
  have e : z' (UnitTorsionStatements.weightSpaceMap Φ (MvPowerSeries.C F.ϖ)) = (F.ϖ : Ql l) := by
    show z' (Φ.ρ₀ (Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.C F.ϖ))) = _
    rw [hz, UniformizerNormLtOne.constant_uniformizer_eq Φ hΦ]
    exact UniformizerNormLtOne.con_pi hZ Φ hΦ F.ϖ
  rw [e]
  by_contra h
  exact hF.coefficientConditions.irr.not_isUnit (LocalLiftingRing.unit_iff.2 h)
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

noncomputable section
namespace Classicality
namespace SmallnessFromGenerators
open T UnitTorsionStatements SmallGenerators
theorem tpSmall_of_parts (h1 : UniformizerSmall) (h2 : LeviGeneratorsSmallOf) : GeneratorsSmallOfInputs := by
  intro hI hC hR hQ hP hY _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j z' hz hs y hy
  rcases hy with hy | ⟨x, w, hw, rfl⟩
  · change y = _ at hy
    subst hy
    exact h1 l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j z' hz hs
  · exact h2 hI hC hR hQ hP hY l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j z' hz hs x w hw
end SmallnessFromGenerators
end Classicality
end
end
section

namespace Classicality
namespace SmallnessFromLeviGenerators
open T UnitTorsionStatements SmallGenerators
theorem generatorsSmallOfInputs_of_leviGeneratorsSmall (h : LeviGeneratorsSmallOf) : GeneratorsSmallOfInputs := SmallnessFromGenerators.tpSmall_of_parts uniformizerSmall_holds h
end SmallnessFromLeviGenerators
end Classicality

end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LeviGeneratorSmallness
open T UnitTorsionStatements SmallGenerators ResidualTorusValues

theorem card_blkB (m : ℕ) : (firstBlock m).card = m := by
  unfold firstBlock
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro a b h
  simp only [posB, Bool.false_eq_true, if_false, Fin.mk.injEq] at h
  exact Fin.ext h

theorem lt_prime (m p : ℕ) (hp : p.Prime) (h : (2 * m).choose m ≤ p) : m < p := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; exact hp.pos
  · have h1 : (2 * m).choose 1 ≤ (2 * m).choose (2 * m / 2) := Nat.choose_le_middle 1 (2 * m)
    rw [Nat.choose_one_right, Nat.mul_div_cancel_left m (by norm_num)] at h1
    omega

theorem val_add_compl {N : ℕ} (B : Finset (Fin N)) : B.val + Bᶜ.val = (Finset.univ : Finset (Fin N)).val := by
  rw [← Finset.disjUnion_eq_union B Bᶜ disjoint_compl_right |>.trans (Finset.union_compl B) |> congrArg Finset.val]
  rfl

theorem blk_eq (hR : ResSep) {l : ℕ} [Fact l.Prime] (m l₂ N₀ : ℕ) (B : Finset (Fin (2 * m))) (tv τ : Fin (2 * m) → Ql l)
    (θ₀ θ₁ : Ql l) (hl : l₂.Prime) (hm : m < l₂) (hl2 : l₂ ≠ l) (hN : N₀.Coprime l₂) (h0 : θ₀ ^ l₂ = 1) (h1 : θ₁ ^ l₂ = 1)
    (h01 : θ₀ ≠ θ₁) (hB : B.card = m) (hs : ∀ a, ‖(τ a / if a ∈ B then θ₀ else θ₁) ^ N₀ - 1‖ < 1)
    (hA : Finset.univ.val.map tv = Finset.univ.val.map τ) (hP : ‖(B.val.map tv).prod - ∏ a ∈ B, τ a‖ < 1) :
    B.val.map tv = B.val.map τ ∧ Bᶜ.val.map tv = Bᶜ.val.map τ := by
  have n0 : θ₀ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at h0; exact zero_ne_one h0
  have n1 : θ₁ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at h1; exact zero_ne_one h1
  have e0 : (B.val.map fun a => τ a / θ₀).map (· * θ₀) = B.val.map τ := by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => div_mul_cancel₀ _ n0
  have e1 : (Bᶜ.val.map fun a => τ a / θ₁).map (· * θ₁) = Bᶜ.val.map τ := by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => div_mul_cancel₀ _ n1
  have key := hR l m l₂ N₀ (B.val.map fun a => τ a / θ₀) (Bᶜ.val.map fun a => τ a / θ₁) (B.val.map tv) θ₀ θ₁ hl hm hl2 hN
    h0 h1 h01 (by rw [Multiset.card_map]; exact hB) (by rw [Multiset.card_map]; exact hB) ?_ ?_ ?_
  · have hb : B.val.map tv = B.val.map τ := key.trans e0
    refine ⟨hb, ?_⟩
    have := hA
    rw [← val_add_compl B, Multiset.map_add, Multiset.map_add, hb] at this
    exact add_left_cancel this
  · intro x hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      have := hs a; rwa [if_pos (Finset.mem_def.2 ha)] at this
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      have := hs a; rwa [if_neg (Finset.mem_compl.1 (Finset.mem_def.2 ha))] at this
  · rw [e0, e1, ← Multiset.map_add, val_add_compl, ← hA]
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ B))
  · rw [e0]; exact hP

theorem leviGeneratorsSmallOf_holds (hV : ResidualTorusValueOf) : LeviGeneratorsSmallOf := by
  intro hIP hCC hRS hCQ hPE hRF _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hd o Φ hΦ j z' h1 h2 x w hw
  obtain ⟨tv, hA1, hA2, hA3⟩ := hV hIP hCC hCQ hPE hRF l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hd o Φ hΦ j z' h1 h2 x.1
  obtain ⟨θ₀, θ₁, e0, e1, e01, hs⟩ := h𝒢.sep x.1
  obtain ⟨hl, hch, hl2, hN, -⟩ := h𝒢.th
  have key := blk_eq hRS Rank.r 𝒢.l₂ 𝒢.N₀ (firstBlock Rank.r) tv (fun a => (((𝒢.τ (x.1, a) : (OE E)ˣ) : OE E) : Ql l)) θ₀ θ₁
    hl (lt_prime _ _ hl hch) hl2 hN e0 e1 e01 (card_blkB _) hs hA2 hA3
  rw [hA1 x rfl w hw]
  rcases x with ⟨i, b, d⟩
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [key.2, sub_self, norm_zero]; exact zero_lt_one
  · simp only [if_true]
    rw [key.1, sub_self, norm_zero]; exact zero_lt_one
end LeviGeneratorSmallness
end Classicality
end
end
section

open ChangeOfWeight Filter
open NormFunctor.DiamondLaurentRing (DiamondLaurentAlgebra tUnit rAct)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LaurentEsymmInvariance
theorem map_esymm {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (s : Multiset R) (d : ℕ) :
    g (s.esymm d) = (s.map g).esymm d := by
  simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type}
  [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) {O : Type} [CommRing O] [Algebra O A]
theorem lau_laurentVar (n : ℕ) (z : PlaceRankIndex q m) : 𝒬.laurentToHecke J n (laurentVar O z) = ((𝒬.t J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
  unfold GlobalLevelData.laurentToHecke laurentVar
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single (Pi.single z 1) (1 : O)) = _
  rw [AddMonoidAlgebra.liftNC_single]
  have h1 : ((((𝒬.o J n).comp (algebraMap O A)) : O →+ 𝒬.R J n) (1 : O)) = 1 :=
    map_one ((𝒬.o J n).comp (algebraMap O A))
  rw [h1, one_mul]
  show ((∏ z', 𝒬.t J n z' ^ (Pi.single z 1 : PlaceRankIndex q m → ℤ) z' : (𝒬.R J n)ˣ) : 𝒬.R J n) = _
  congr 1
  rw [Finset.prod_eq_single z (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, zpow_one]
theorem lau_algebraMap (n : ℕ) (c : O) : 𝒬.laurentToHecke J n (algebraMap O (LaurentRingAtQ O q m) c) = 𝒬.o J n (algebraMap O A c) := by
  unfold GlobalLevelData.laurentToHecke
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 0 c) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp
end
theorem univ_map_perm {R : Type} {m : ℕ} (σ : Equiv.Perm (Fin m)) (h : Fin m → R) :
    (Finset.univ : Finset (Fin m)).val.map (fun a => h (σ a)) = Finset.univ.val.map h := by
  rw [show (fun a => h (σ a)) = h ∘ σ from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]
section
variable {T : Type} [CommRing T] {q m M : ℕ}
theorem smul_laurentVariable (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) :
    w • ((levelLaurentUnit T q m M z : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) = ((levelLaurentUnit T q m M (w • z) : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) := by
  unfold levelLaurentUnit
  exact NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z
theorem smul_tLi (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) :
    w • (((levelLaurentUnit T q m M z)⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) = (((levelLaurentUnit T q m M (w • z))⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) := by
  have h : (w • (((levelLaurentUnit T q m M z)⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M)) * ((levelLaurentUnit T q m M (w • z) : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) = 1 := by
    rw [← smul_laurentVariable, ← smul_mul', Units.inv_mul, smul_one]
  exact Units.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)
theorem esymm_fixed (g : PlaceRankIndex q m → LevelLaurentRing T q m M) (hg : ∀ (w : NormFunctor.WQ q m) z, w • g z = g (w • z)) (i : Fin q)
    (π : Equiv.Perm (Fin m)) (d : ℕ) (w : NormFunctor.WQ q m) :
    w • ((Finset.univ : Finset (Fin m)).val.map fun a => g (i, π a)).esymm d =
      ((Finset.univ : Finset (Fin m)).val.map fun a => g (i, π a)).esymm d := by
  have e := map_esymm (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) w)
    ((Finset.univ : Finset (Fin m)).val.map fun a => g (i, π a)) d
  simp only [MulSemiringAction.toRingHom_apply] at e
  rw [e, Multiset.map_map]
  have h1 : (Finset.univ : Finset (Fin m)).val.map ((fun x => w • x) ∘ fun a => g (i, π a)) =
      (Finset.univ : Finset (Fin m)).val.map fun a => g (i, (π.trans (w i)) a) := by
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, hg]
    rfl
  rw [h1, univ_map_perm (π.trans (w i)) (fun a => g (i, a)), ← univ_map_perm π (fun a => g (i, a))]
end
end LaurentEsymmInvariance
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BlockIndexPositions
open T UnitTorsionStatements BlockSymmetricValues LaurentEsymmInvariance
theorem posB_inj (m : ℕ) (b : Bool) : Function.Injective (posB m b) := by
  intro a a' h
  cases b <;> simp only [posB, Bool.false_eq_true, if_false, if_true, Fin.mk.injEq] at h <;> exact Fin.ext (by omega)
theorem blk_val (m : ℕ) : (firstBlock m).val = (Finset.univ : Finset (Fin m)).val.map (posB m false) := by
  rw [firstBlock, Finset.image_val_of_injOn (fun a _ a' _ h => posB_inj m false h)]
theorem compl_blkB_eq_image (m : ℕ) : (firstBlock m)ᶜ = (Finset.univ : Finset (Fin m)).image (posB m true) := by
  ext a
  simp only [firstBlock, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, posB, Bool.false_eq_true, if_false,
    if_true]
  constructor
  · intro h
    have ha : m ≤ a.val := by
      by_contra hc
      exact h ⟨⟨a.val, by omega⟩, Fin.ext (by simp)⟩
    exact ⟨⟨a.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    simp [Fin.ext_iff] at hj
    omega
theorem compl_blkB_val (m : ℕ) : (firstBlock m)ᶜ.val = (Finset.univ : Finset (Fin m)).val.map (posB m true) := by
  rw [compl_blkB_eq_image, Finset.image_val_of_injOn (fun a _ a' _ h => posB_inj m true h)]
theorem univ_val (m : ℕ) : (Finset.univ : Finset (Fin (2 * m))).val = (firstBlock m).val + (firstBlock m)ᶜ.val := by
  have e := Finset.disjUnion_eq_union (firstBlock m) (firstBlock m)ᶜ disjoint_compl_right
  rw [Finset.union_compl] at e
  rw [← e]; rfl
end BlockIndexPositions
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace WeylInvariantRepresentative
open T UnitTorsionStatements BlockSymmetricValues LaurentEsymmInvariance BlockIndexPositions
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsDiscreteValuationRing (OE E)]
def TT (F : UnitaryHeckeFrame l E L q U) (i : Fin q) (n : ℕ) (b : Bool) : Multiset (F.𝒬₂.R F.I n) :=
  if b then (Finset.univ : Finset (Fin Rank.r)).val.map fun a => ((F.𝒬₂.t F.I n (Fin.castAdd q i, (Equiv.refl _) a) : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n)
  else (Finset.univ : Finset (Fin Rank.r)).val.map fun a =>
    (((F.𝒬₂.t F.I n (Fin.natAdd q i, Fin.revPerm a))⁻¹ : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n)
theorem rho_lau_laurentVar_false (hZ : Z.Ok) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    Z.ρ n (F.𝒬t.laurentToHecke F.I n (laurentVar (OE E) (i, posB Rank.r false a))) = ((F.𝒬₂.t F.I n (Fin.castAdd q i, a) : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := by
  rw [lau_laurentVar]; exact (hZ.rho.fst n i a).2
theorem rho_lau_laurentVar_true (hZ : Z.Ok) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    Z.ρ n (F.𝒬t.laurentToHecke F.I n (laurentVar (OE E) (i, posB Rank.r true a))) =
      (((F.𝒬₂.t F.I n (Fin.natAdd q i, a.rev))⁻¹ : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := by
  rw [lau_laurentVar]; exact Units.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact (hZ.rho.snd n i a).2)
theorem rho_blk (hZ : Z.Ok) (n : ℕ) (i : Fin q) (b : Bool) (d : ℕ) :
    Z.ρ n (F.𝒬t.laurentToHecke F.I n (((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => laurentVar (OE E) (i, a)).esymm d)) =
      (TT F i n b).esymm d := by
  rw [← RingHom.comp_apply, map_esymm, Multiset.map_map]
  cases b
  · simp only [Bool.false_eq_true, if_false, TT]
    rw [compl_blkB_val, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, rho_lau_laurentVar_true hZ, Fin.revPerm_apply]
  · simp only [if_true, TT]
    rw [blk_val, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, rho_lau_laurentVar_false hZ, Equiv.refl_apply]
theorem rho_lau_phiL (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (n : ℕ) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) :
    Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)) =
      (TT F x.1 n x.2.1).esymm x.2.2 - F.𝒬₂.o F.I n (((if x.2.1 then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => ((𝒢.τ (x.1, a) : (OE E)ˣ) : OE E)).esymm x.2.2) := by
  rw [blockEsymmSub, map_sub, map_sub, rho_blk hZ, lau_algebraMap, hZ.rho.o n]
  rfl
theorem TT_fixed (i : Fin q) (n : ℕ) (b : Bool) (d : ℕ) (w : NormFunctor.WQ (q + q) Rank.r) :
    w • (TT F i n b).esymm d = (TT F i n b).esymm d := by
  cases b
  · exact esymm_fixed (fun z => (((F.𝒬₂.t F.I n z)⁻¹ : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n))
      (fun w z => by simp only [GlobalLevelData.t]; exact smul_tLi w z) (Fin.natAdd q i) Fin.revPerm d w
  · exact esymm_fixed (fun z => ((F.𝒬₂.t F.I n z : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n))
      (fun w z => by simp only [GlobalLevelData.t]; exact smul_laurentVariable w z) (Fin.castAdd q i) (Equiv.refl _) d w
theorem o_fixed (n : ℕ) (c : OE E) (w : NormFunctor.WQ (q + q) Rank.r) : w • F.𝒬₂.o F.I n c = F.𝒬₂.o F.I n c := by
  simp only [GlobalLevelData.o, RingHom.comp_apply]
  exact NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ (q + q) Rank.r) w _
def invariantRepresentative (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) (n : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n :=
  ⟨Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)), fun w => by rw [rho_lau_phiL hZ, smul_sub, TT_fixed, o_fixed]⟩
theorem val_wrep_eq (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) (n : ℕ) :
    InvariantRing.val _ _ (invariantRepresentative hZ 𝒢 x n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)) := rfl
end
end WeylInvariantRepresentative
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PointAgreement
open T UnitTorsionStatements BlockSymmetricValues LaurentEsymmInvariance BlockIndexPositions WeylInvariantRepresentative
theorem aug_inl₂ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (R₀ : Type) [CommRing R₀] [Algebra O R₀]
    (ε : A →ₐ[O] O) (x : R₀) : TensorExtensionRing.aug R₀ ε (TensorExtensionRing.inl O A R₀ x) = x := by
  show Algebra.TensorProduct.lift _ _ _ (x ⊗ₜ 1) = x
  simp [Algebra.TensorProduct.lift_tmul]
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsDiscreteValuationRing (OE E)]
def constantPolynomialHom (F : UnitaryHeckeFrame l E L q U) : (∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) →+* ConePolynomialRing F :=
  RingHom.pi fun n => (MvPolynomial.C.comp (TensorExtensionRing.inl _ _ _)).comp (Pi.evalRingHom _ n)
def constantPolynomialHomTilde (F : UnitaryHeckeFrame l E L q U) : (∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) →+* F.UnitaryPolynomialRing :=
  RingHom.pi fun n => (MvPolynomial.C.comp (TensorExtensionRing.inl _ _ _)).comp (Pi.evalRingHom _ n)
theorem zP_psi2_eq_zeta_C [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) :
    Φ.pointOnSecondRing (constantPolynomialHom F y) = Z.ζ (fun n => MvPolynomial.C (y n)) := by
  unfold PowerSeriesCellFamily.pointOnSecondRing PowerSeriesCellFamily.pointOnFirstRing
  simp only [RingHom.comp_apply]
  congr 1
  funext n
  simp only [constantPolynomialHom, piPolynomialAugmentation, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, monomialSubstitution₂,
    MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, aug_inl₂]
theorem rho0_constantPolynomialHomTilde [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (y : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) :
    Φ.ρ₀ (constantPolynomialHomTilde F y) = constantPolynomialHom F (fun n => Z.ρW n (y n)) := by
  funext n
  show MvPolynomial.map (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom
    (MvPolynomial.C (TensorExtensionRing.inl _ _ _ (y n))) = _
  erw [MvPolynomial.map_C]
  congr 1
theorem agree [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (z' : ConePolynomialRing F →+* Ql l)
    (h₁ : ∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) (y : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) :
    z' (constantPolynomialHom F (fun n => Z.ρW n (y n))) = Φ.pointOnSecondRing (constantPolynomialHom F (fun n => Z.ρW n (y n))) := by
  rw [← rho0_constantPolynomialHomTilde Φ y, h₁]; rfl
end
end PointAgreement
end Classicality
end
end
