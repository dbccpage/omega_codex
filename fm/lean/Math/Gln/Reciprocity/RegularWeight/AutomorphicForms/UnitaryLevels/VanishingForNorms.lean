import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.FreeModelComplexes
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.TowerVanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ComparisonLemmas
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open Classicality (KillsCohomologyAtLevel KillsAllFiniteCohomology bdU UnitaryLines)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def VanCl2 : Prop := ∀ r₀ d q : ℕ, ∃ e : ℕ, Classicality.T.ForallUnitaryData fun {_} L _ _ l q' h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  Rank.r = r₀ → q' = q → Fintype.card (AutomorphicRepresentationsGL.CP L) = d → ∀ (N₁ : ℕ) (g : ∀ n, 𝒬.T J n),
    (∀ n, ∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g n ^ N₁))) →
    (∀ n, ∀ j, AutomorphicCohomology.middleDegree L < j → KillsCohomologyAtLevel Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all (bdU L) n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g n ^ N₁))) →
    let b := fun n => (Fintype.card (NormFunctor.WQ q' (2 * Rank.r)) : 𝒬.WeylInvariantLevelRing J n) * 𝒬.tW J n (g n ^ (N₁ * e))
    (∀ j < AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology (Y := UnitaryLines L) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j b) ∧ ∀ j > AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all (bdU L) j b
end IntegralDuality
end
end
section

open ChangeOfWeight Filter MvPolynomial

noncomputable section
namespace IntegralDuality
namespace AnnihilatorMultiplication
open Classicality

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem kil_mul_left₂ {T : ComplexTower₂ R} {j : ℕ} {b : ∀ n, R n} (c : ∀ n, R n) (h : T.KillsCohomology₂ U j b) : T.KillsCohomology₂ U j (c * b) := by
  intro i
  filter_upwards [h i] with n hn x
  rw [Pi.mul_apply, mul_smul, hn, smul_zero]

theorem killsAllFiniteCohomology_mul {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {j : ℕ} {b : ∀ n, R n} (c : ∀ n, R n)
    (h : KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j b) : KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j (c * b) := by
  intro M hM
  have := kil_mul_left₂ (cR σ c) (h M hM)
  have e : cR σ c * cR σ b = cR σ (c * b) := funext fun n => (C_mul).symm
  rwa [e] at this

theorem killsAllFiniteCohomology_of_killsCohomologyAtLevel (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (b : ∀ n, R n)
    (h : ∀ n, KillsCohomologyAtLevel 𝒳 P 𝒜 ℬ n j (b n)) : KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j b := by
  intro M hM i
  obtain ⟨k, hk⟩ := hM i
  filter_upwards [𝒳.lim.eventually (eventually_ge_atTop k)] with n hn
  refine h n (M.q i) ?_
  rw [eq_bot_iff]
  intro v hv
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro x hx w _
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (M.F i) w
    show x • (Submodule.Quotient.mk w : M.X ⧸ M.F i) ∈ (⊥ : Submodule A (M.X ⧸ M.F i))
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hk x (Ideal.pow_le_pow_right hn hx) w
  · intro x y hx hy
    rw [Submodule.mem_bot] at hx hy ⊢
    rw [hx, hy, add_zero]
end

end AnnihilatorMultiplication
end IntegralDuality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial

noncomputable section
namespace IntegralDuality
namespace NormAnnihilation
open Classicality

section
variable {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem killsAllFiniteCohomology_pow_mono {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {j : ℕ} {g : ∀ n, R n} {a b : ℕ}
    (h : KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j (g ^ a)) (hab : a ≤ b) : KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j (g ^ b) := by
  have := IntegralDuality.AnnihilatorMultiplication.killsAllFiniteCohomology_mul (g ^ (b - a)) h
  rwa [← pow_add, Nat.sub_add_cancel hab] at this

theorem vanS_of_topS {𝒞 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {D : ℕ} {δ : ∀ n, ι → (R n)ˣ}
    {Pl : ∀ n, ι → R n} (h : Classicality.QuotientCohomologyVanishesAbove 𝒞 P 𝒜 ℬ D δ Pl) (S : Set ι) (j : ℕ) (hj : D < j) :
    VanishingShiftDefs.QuotientCohomologyVanishesAt 𝒞 P 𝒜 ℬ δ Pl S j := by
  intro M _ i
  refine Eventually.of_forall fun n x => ?_
  have := h n S (M.q i) j hj
  exact Subsingleton.elim (α := ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)) (M.q i))) j) x 0

theorem killsAllFiniteCohomology_one_of_vanS {𝒞 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {D : ℕ} {δ : ∀ n, ι → (R n)ˣ}
    {Pl : ∀ n, ι → R n} (h : ∀ j, D < j → VanishingShiftDefs.QuotientCohomologyVanishesAt 𝒞 P 𝒜 ℬ δ Pl ∅ j) : ∀ j > D, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j 1 := by
  intro j hj M hM i
  filter_upwards [h j hj M hM i] with n hn x
  obtain ⟨Z, hZ⟩ := NoRelationExactSequence.noRelationShortExact_holds A (R n) Γ ι (𝒞.F n) (δ n) (Pl n)
  obtain ⟨hZs, a, b, ha, hb, hab⟩ := hZ (ModuleCat.of A (M.q i).X)
  obtain ⟨f, g, hs⟩ := InducedCochainExactness.inducedCochainExact_holds A (R n) Γ 𝒢 σ Y P 𝒜 ℬ Z (𝒞.F n) _ (M.q i) a b ha hb hab
  obtain ⟨δ', hex, -⟩ := snake_lemma_holds (MvPolynomial σ (R n))
  let x' : (cyC 𝒜 ℬ (indRep P (𝒞.F n) (M.q i))).H j := x
  have hx : x' ∈ LinearMap.ker (g.hmap j) := LinearMap.mem_ker.2 (hn _)
  rw [← ((hex _ _ _ f g hs).2 j).1] at hx
  obtain ⟨y, hy⟩ := hx
  have hy0 : y = 0 := by
    have := VanishingShiftInduction.kilC_of_subsingleton (P := P) (𝒜 := 𝒜) (ℬ := ℬ) (Mi := M.q i) Z (hZs) j 1 y
    rwa [one_smul] at this
  show (cR σ (1 : ∀ n, R n) n) • x = 0
  have e : x = 0 := by
    show x' = 0
    rw [← hy, hy0, map_zero]
  rw [e, smul_zero]
end

section
variable {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)]

theorem card_mul_annihilates {ℰ : PrimeToPFunctor A Γ U R} {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s} {i} (hD : IsNorm ℰ 𝒟 s i)
    {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {j : ℕ} (x : ∀ n, R n) (t : ∀ n, InvariantRing (R n) W)
    (ht : ∀ n, InvariantRing.val _ W (t n) = x n) (h : KillsAllFiniteCohomology ℰ P 𝒜 ℬ j x) :
    KillsAllFiniteCohomology 𝒟 P 𝒜 ℬ j fun n => (Fintype.card W : InvariantRing (R n) W) * t n := by
  intro M hM
  have hM' : ℰ.Sees M := by unfold PrimeToPFunctor.Sees at hM ⊢; rwa [hD.I] at hM
  have e : upW W σ R (cR σ t) = cR σ x := funext fun n => by
    simp [upW, cR, ht]
  have key := (Classicality.normK_holds A Γ 𝒢 σ Y U R ℰ P 𝒜 ℬ W 𝒟 s i M [] j hD).1 (cR σ t) (by rw [e]; exact h M hM')
  have e2 : cR σ (fun n => (Fintype.card W : InvariantRing (R n) W) * t n) =
      (Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * cR σ t := funext fun n => by
    simp [cR]
  rw [e2]
  exact key

theorem core {𝒞 ℰ : PrimeToPFunctor A Γ U R} [Fintype ι] {Mc : ℕ → ℕ} {δ : ∀ n, ι → (R n)ˣ} {Pl : ∀ n, ι → R n}
    (hE : IsElim 𝒞 ℰ Mc δ Pl) {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s} {i} (hD : IsNorm ℰ 𝒟 s i)
    {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬl ℬh : IntegralDuality.InvariantDownwardFamily Γ Y} {mid D : ℕ} (hmid : mid ≤ D) (hTop : QuotientCohomologyVanishesAbove 𝒞 P 𝒜 ℬh D δ Pl)
    (G : ∀ n, R n) (t : ∀ n, InvariantRing (R n) W) (ht : ∀ n, InvariantRing.val _ W (t n) = G n ^ (D + 1) ^ Fintype.card ι)
    (h1 : ∀ j < mid, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬl j G) (h2 : ∀ j > mid, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬh j G) :
    (∀ j < mid, KillsAllFiniteCohomology 𝒟 P 𝒜 ℬl j fun n => (Fintype.card W : InvariantRing (R n) W) * t n) ∧
      ∀ j > mid, KillsAllFiniteCohomology 𝒟 P 𝒜 ℬh j fun n => (Fintype.card W : InvariantRing (R n) W) * t n := by
  have ht' : ∀ n, InvariantRing.val _ W (t n) = (G ^ (D + 1) ^ Fintype.card ι) n := fun n => by rw [ht, Pi.pow_apply]
  refine ⟨fun j hj => card_mul_annihilates hD _ t ht' ?_, fun j hj => card_mul_annihilates hD _ t ht' ?_⟩
  · have := (Classicality.vShiftR_holds A Γ 𝒢 σ Y U R 𝒞 P 𝒜 ℬl ι ℰ Mc δ Pl G mid D hE).1 h1 j hj
    exact killsAllFiniteCohomology_pow_mono this (Nat.pow_le_pow_left (by omega) _)
  · have hV := vanS_of_topS hTop
    have hEt := VanishingAboveDimension.killsAllFiniteCohomology_of_topN ℰ P 𝒜 ℬh D (VanishingAboveDimension.vanishing_above_of_quotient_vanishing hE P 𝒜 ℬh D hTop)
    have hCt := killsAllFiniteCohomology_one_of_vanS (fun j hj => hV ∅ j hj)
    exact (Classicality.vShiftR_holds A Γ 𝒢 σ Y U R 𝒞 P 𝒜 ℬh ι ℰ Mc δ Pl G mid D hE).2 (fun S j hj => hV S j hj) hEt hCt h2 j hj
end

end NormAnnihilation
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField

noncomputable section
namespace IntegralDuality

theorem vanCl2_of (hB : Classicality.T.UnitaryCohomologyBounds) : IntegralDuality.VanCl2 := by
  intro r₀ d q
  refine ⟨(2 * r₀ ^ 2 * d + 1) ^ Fintype.card (Classicality.PlaceRankIndex q (2 * r₀)), ?_⟩
  intro _ L _ _ l q' h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h0 hUnr hUUd hS₀ hShp hAt hη hl hr hq hd N₁ g h1 h2
  subst hr hq hd
  obtain ⟨-, -, hTop⟩ := hB L l q' h U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ J η c Pk P jp h0 hUnr hUUd hS₀ hShp hAt hη hl
  intro b
  refine NormAnnihilation.core Pk.hE Pk.hD (mid := AutomorphicCohomology.middleDegree L) ?_ hTop (fun n => algebraMap _ _ (g n ^ N₁))
    (fun n => 𝒬.tW J n (g n ^ (N₁ * (2 * IwahoriModel.Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) + 1) ^ Fintype.card (Classicality.PlaceRankIndex q' (2 * IwahoriModel.Rank.r)))))
    (fun n => ?_) (fun j hj => AnnihilatorMultiplication.killsAllFiniteCohomology_of_killsCohomologyAtLevel _ _ _ _ j _ fun n => h1 n j hj)
    (fun j hj => AnnihilatorMultiplication.killsAllFiniteCohomology_of_killsCohomologyAtLevel _ _ _ _ j _ fun n => h2 n j hj)
  · show IwahoriModel.Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) ≤ 2 * IwahoriModel.Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ two_pos
  · show algebraMap _ _ (g n ^ (N₁ * _)) = _
    rw [pow_mul, map_pow]

end IntegralDuality

end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace VariableScaling
section gen
variable {S I : Type} [CommRing S]
def scale₃ (d : I → Sˣ) : MvPolynomial I S →ₐ[S] MvPolynomial I S := aeval fun i => C (d i : S) * X i
theorem rescale_X₂ (d : I → Sˣ) (i : I) : scale₃ d (X i) = C (d i : S) * X i := aeval_X _ _
theorem scale_C (d : I → Sˣ) (s : S) : scale₃ d (C s) = C s := by
  rw [← algebraMap_eq]; exact (scale₃ d).commutes s
theorem rescale_rescale_inv (d : I → Sˣ) (p : MvPolynomial I S) : scale₃ d (scale₃ (fun i => (d i)⁻¹) p) = p := by
  have h : (scale₃ d).comp (scale₃ fun i => (d i)⁻¹) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, rescale_X₂, map_mul, scale_C, AlgHom.id_apply, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
  exact AlgHom.congr_fun h p
end gen

section tw
variable {T E : Type} [CommRing T] [AddCommGroup E]
def kMon (κ : Multiplicative E →* Tˣ) : Multiplicative E →* AddMonoidAlgebra T E where
  toFun p := AddMonoidAlgebra.single (Multiplicative.toAdd p) (κ p : T)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' p p' := by rw [AddMonoidAlgebra.single_mul_single, κ.map_mul, Units.val_mul]; rfl
def twR (φ : T →+* T) (κ : Multiplicative E →* Tˣ) : AddMonoidAlgebra T E →+* AddMonoidAlgebra T E :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp φ) (kMon κ) fun _ _ => Commute.all _ _
theorem twR_single (φ : T →+* T) (κ : Multiplicative E →* Tˣ) (p : E) (c : T) :
    twR φ κ (AddMonoidAlgebra.single p c) = AddMonoidAlgebra.single p (φ c * κ (Multiplicative.ofAdd p)) := by
  rw [twR, AddMonoidAlgebra.liftNCRingHom_single]
  show AddMonoidAlgebra.single 0 (φ c) * AddMonoidAlgebra.single _ _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]; rfl
theorem twR_twR_eq_self (φ φ' : T →+* T) (κ κ' : Multiplicative E →* Tˣ) (h : ∀ c, φ (φ' c) = c)
    (hk : ∀ p, φ (κ' p : T) * κ p = 1) (x : AddMonoidAlgebra T E) : twR φ κ (twR φ' κ' x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single p c => rw [twR_single, twR_single, map_mul, h, mul_assoc, hk, mul_one]
theorem twR_single_zero (φ : T →+* T) (κ : Multiplicative E →* Tˣ) (c : T) :
    twR φ κ (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 (φ c) := by
  rw [twR_single]; simp
theorem twR_single_one (φ : T →+* T) (κ : Multiplicative E →* Tˣ) (p : E) :
    twR φ κ (AddMonoidAlgebra.single p 1) = AddMonoidAlgebra.single 0 (κ (Multiplicative.ofAdd p) : T) * AddMonoidAlgebra.single p 1 := by
  rw [twR_single, AddMonoidAlgebra.single_mul_single, zero_add, map_one, one_mul, mul_one]
theorem twR_constant (φ : T →+* T) (κ : Multiplicative E →* Tˣ) (c : T) :
    twR φ κ (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 (φ c) := twR_single_zero φ κ c
end tw

section spec
open Classicality
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A O : Type} [CommRing A] [CommRing O] [Algebra O A] (J : Ideal A) (n : ℕ)
def oS : O →+* A ⧸ J ^ Λ.κ n := (Ideal.Quotient.mk _).comp (algebraMap O A)
def exponentWeight (x : Fin q → Oˣ) : Multiplicative (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) →* Oˣ where
  toFun p := ∏ z : PlaceRankIndex q m, x z.1 ^ (-(Multiplicative.toAdd p).2 z)
  map_one' := by simp
  map_mul' p p' := by
    simp only [toAdd_mul, Prod.snd_add, Pi.add_apply, neg_add, zpow_add, Finset.prod_mul_distrib]
theorem exponentWeight_inv (x : Fin q → Oˣ) (p) : exponentWeight (l := l) (m := m) n (fun i => (x i)⁻¹) p = (exponentWeight n x p)⁻¹ := by
  simp [exponentWeight, inv_zpow', Finset.prod_inv_distrib]
def kap (x : Fin q → Oˣ) : Multiplicative (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) →* (𝒬.T J n)ˣ :=
  (Units.map (C.comp (oS (O := O) (Λ := Λ) J n)).toMonoidHom).comp (exponentWeight n x)
theorem kap_val (x : Fin q → Oˣ) (p) : (kap 𝒬 J n x p : 𝒬.T J n) = C (oS (O := O) (Λ := Λ) J n (exponentWeight n x p : O)) := rfl
def twistCoefficientMap (d : 𝒬.I n → Oˣ) : 𝒬.T J n →ₐ[A ⧸ J ^ Λ.κ n] 𝒬.T J n := scale₃ fun i => Units.map (oS (O := O) (Λ := Λ) J n).toMonoidHom (d i)
def rhoH (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) : 𝒬.R J n →+* 𝒬.R J n :=
  twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x)
theorem rhoH_single (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) (p) (c : 𝒬.T J n) :
    rhoH 𝒬 J n d x (AddMonoidAlgebra.single p c) = AddMonoidAlgebra.single p (twistCoefficientMap 𝒬 J n d c * C (oS (O := O) (Λ := Λ) J n (exponentWeight n x (Multiplicative.ofAdd p) : O))) :=
  twR_single _ _ p c
theorem rhoH_rhoH_inv (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) (r : 𝒬.R J n) :
    rhoH 𝒬 J n d x (rhoH 𝒬 J n (fun i => (d i)⁻¹) (fun i => (x i)⁻¹) r) = r := by
  refine twR_twR_eq_self _ _ _ _ (fun c => ?_) (fun p => ?_) r
  · show (twistCoefficientMap 𝒬 J n d) ((twistCoefficientMap 𝒬 J n _) c) = c
    unfold twistCoefficientMap
    have : (fun i => Units.map (oS (O := O) (Λ := Λ) J n).toMonoidHom (d i)⁻¹) =
        fun i => (Units.map (oS (O := O) (Λ := Λ) J n).toMonoidHom (d i))⁻¹ := funext fun i => map_inv _ _
    rw [this]; exact rescale_rescale_inv _ c
  · rw [kap_val, kap_val]
    show twistCoefficientMap 𝒬 J n d _ * _ = 1
    rw [twistCoefficientMap, scale_C, exponentWeight_inv, ← C_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, C_1]
def twistRingEquiv₃ (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) : 𝒬.R J n ≃+* 𝒬.R J n :=
  { toFun := rhoH 𝒬 J n d x
    invFun := rhoH 𝒬 J n (fun i => (d i)⁻¹) (fun i => (x i)⁻¹)
    left_inv := fun r => by
      have := rhoH_rhoH_inv 𝒬 J n (fun i => (d i)⁻¹) (fun i => (x i)⁻¹) r
      simp only [inv_inv] at this; exact this
    right_inv := fun r => rhoH_rhoH_inv 𝒬 J n d x r
    map_mul' := map_mul _
    map_add' := map_add _ }
theorem twistRingEquiv_apply (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) (r) : twistRingEquiv₃ 𝒬 J n d x r = rhoH 𝒬 J n d x r := rfl
end spec
end VariableScaling
end IntegralDuality
end
end
section

open ChangeOfWeight MvPolynomial Classicality
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace TwistOnInvariants
open VariableScaling
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A O : Type} [CommRing A] [CommRing O] [Algebra O A] (J : Ideal A) (n : ℕ) (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ)
theorem exponentWeight_diamond (a : PlaceRankIndex q m → ZMod (l ^ n)) : exponentWeight (l := l) n x (Multiplicative.ofAdd (a, (0 : PlaceRankIndex q m → ℤ))) = 1 := by
  simp [exponentWeight]
theorem exponentWeight_t [DecidableEq (PlaceRankIndex q m)] (z : PlaceRankIndex q m) (a : PlaceRankIndex q m → ZMod (l ^ n)) :
    exponentWeight (l := l) n x (Multiplicative.ofAdd (a, (Pi.single z (1 : ℤ) : PlaceRankIndex q m → ℤ))) = (x z.1)⁻¹ := by
  show ∏ z' : PlaceRankIndex q m, x z'.1 ^ (-((Pi.single z (1 : ℤ) : PlaceRankIndex q m → ℤ) z')) = _
  rw [Finset.prod_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp
theorem rho_o (a : A) : rhoH 𝒬 J n d x (𝒬.o J n a) = 𝒬.o J n a := by
  have h := twR_single_zero (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) (C (Ideal.Quotient.mk _ a))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, twistCoefficientMap, scale_C] at h
  exact h
theorem rho_del (z : PlaceRankIndex q m) : rhoH 𝒬 J n d x (𝒬.δ J n z) = 𝒬.δ J n z := by
  show (twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) (NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z).val : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) = (NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z).val
  simp only [NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit]
  rw [twR_single_one, kap_val, exponentWeight_diamond]
  simp [AddMonoidAlgebra.one_def]
theorem rho_t (z : PlaceRankIndex q m) : rhoH 𝒬 J n d x (𝒬.t J n z) = 𝒬.o J n (algebraMap O A ((x z.1)⁻¹ : Oˣ)) * 𝒬.t J n z := by
  show (twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) (NormFunctor.DiamondLaurentRing.tUnit z).val : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) =
    AddMonoidAlgebra.single 0 (C (Ideal.Quotient.mk _ (algebraMap O A ((x z.1)⁻¹ : Oˣ)))) * (NormFunctor.DiamondLaurentRing.tUnit z).val
  simp only [NormFunctor.DiamondLaurentRing.tUnit]
  rw [twR_single_one, kap_val, exponentWeight_t]
  rfl
theorem rho_op (i : 𝒬.I n) : rhoH 𝒬 J n d x (𝒬.op J n i) = 𝒬.o J n (algebraMap O A (d i : O)) * 𝒬.op J n i := by
  have h : (twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) (AddMonoidAlgebra.single 0 (X i)) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) =
      AddMonoidAlgebra.single 0 (C (Ideal.Quotient.mk _ (algebraMap O A (d i : O)))) * AddMonoidAlgebra.single 0 (X i) := by
    rw [AddMonoidAlgebra.single_mul_single, add_zero, twR_single_zero]
    simp [twistCoefficientMap, rescale_X₂, oS]
  exact h
theorem unitsMap_rhoH_t (z : PlaceRankIndex q m) : Units.map (rhoH 𝒬 J n d x).toMonoidHom (𝒬.t J n z) =
    Units.map ((𝒬.o J n).comp (algebraMap O A)).toMonoidHom (x z.1)⁻¹ * 𝒬.t J n z :=
  Units.ext (rho_t 𝒬 J n d x z)
theorem rhoH_t_inv (z : PlaceRankIndex q m) : rhoH 𝒬 J n d x ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val =
    𝒬.o J n (algebraMap O A (x z.1 : O)) * ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val := by
  have h := congrArg (fun u : (𝒬.R J n)ˣ => ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n)) (unitsMap_rhoH_t 𝒬 J n d x z)
  simp only [← map_inv, mul_inv_rev, inv_inv, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_comp,
    Function.comp_apply] at h
  rw [mul_comm]; exact h
theorem laurent_single_eq_mul_prod (e : PlaceRankIndex q m → ℤ) (o : O) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single e o) = 𝒬.o J n (algebraMap O A o) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _
theorem rho_prod (e : PlaceRankIndex q m → ℤ) : rhoH 𝒬 J n d x ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) =
    𝒬.o J n (algebraMap O A ((∏ z : PlaceRankIndex q m, (x z.1)⁻¹ ^ e z : Oˣ) : O)) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
  have h : Units.map (rhoH 𝒬 J n d x).toMonoidHom (∏ z, 𝒬.t J n z ^ e z) =
      Units.map ((𝒬.o J n).comp (algebraMap O A)).toMonoidHom (∏ z : PlaceRankIndex q m, (x z.1)⁻¹ ^ e z) * ∏ z, 𝒬.t J n z ^ e z := by
    simp only [map_prod, map_zpow, unitsMap_rhoH_t, mul_zpow, Finset.prod_mul_distrib]
  exact congrArg Units.val h
def twL (c : LaurentRingAtQ O q m) : LaurentRingAtQ O q m :=
  c.coeff.sum fun e y => AddMonoidAlgebra.single e (y * ((∏ w : PlaceRankIndex q m, (x w.1)⁻¹ ^ e w : Oˣ) : O))
theorem rhoH_laurent (c : LaurentRingAtQ O q m) : rhoH 𝒬 J n d x (𝒬.laurentToHecke J n c) = 𝒬.laurentToHecke J n (twL x c) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp [twL]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, twL, twL, twL, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by rw [add_mul, AddMonoidAlgebra.single_add]), map_add]
  | single e y =>
    rw [twL, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), laurent_single_eq_mul_prod, laurent_single_eq_mul_prod, map_mul, rho_o,
      rho_prod, ← mul_assoc, ← map_mul, ← map_mul]
theorem rho_fam {h : ℕ} (η : Fin h → A) (c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
    (hc : ∀ z a, c' n z a = twL x (c n z a)) (z : PlaceRankIndex q m) : rhoH 𝒬 J n d x (𝒬.P J η c n z) = 𝒬.P J η c' n z := by
  unfold GlobalLevelData.P
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul, rho_o, rhoH_laurent, hc]
theorem elim_map {R : Type} [CommRing R] {ι : Type} (f : R →+* R) (δ : ι → Rˣ) (P P' : ι → R)
    (h : ∀ l, f ((δ l : R) - 1 - P l) = (δ l : R) - 1 - P' l) : (diamondEliminationIdeal δ P).map f = diamondEliminationIdeal δ P' := by
  rw [diamondEliminationIdeal, diamondEliminationIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1; ext y; simp [h]
theorem rho_elim {h : ℕ} (η : Fin h → A) (c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
    (hc : ∀ z a, c' n z a = twL x (c n z a)) : (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)).map (rhoH 𝒬 J n d x) = diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c' n) :=
  elim_map _ _ _ _ fun z => by rw [map_sub, map_sub, map_one, rho_del, rho_fam 𝒬 J n d x η c c' hc]
theorem exponentWeight_weyl_invariant (w : NormFunctor.WQ q m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) :
    exponentWeight n x (Multiplicative.ofAdd (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p)) = exponentWeight n x (Multiplicative.ofAdd p) := by
  show ∏ z : PlaceRankIndex q m, x z.1 ^ (-(p.2 (w⁻¹ • z))) = ∏ z : PlaceRankIndex q m, x z.1 ^ (-(p.2 z))
  exact (Fintype.prod_equiv (MulAction.toPerm w) _ _ fun y => by simp [MulAction.toPerm_apply]; rfl).symm
theorem rho_w (w : NormFunctor.WQ q m) (r : 𝒬.R J n) : rhoH 𝒬 J n d x (w • r) = w • rhoH 𝒬 J n d x r := by
  show twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) (NormFunctor.DiamondLaurentRing.actHom (NormFunctor.WQ q m) w r) =
    NormFunctor.DiamondLaurentRing.actHom (NormFunctor.WQ q m) w (twR (twistCoefficientMap 𝒬 J n d).toRingHom (kap 𝒬 J n x) r)
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single p c =>
    have e : ∀ (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) (c : 𝒬.T J n), NormFunctor.DiamondLaurentRing.actHom (NormFunctor.WQ q m) w (AddMonoidAlgebra.single p c) =
        AddMonoidAlgebra.single (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p) c := fun p c => AddMonoidAlgebra.domCongr_single _ _ _
    rw [e, twR_single, twR_single, e, kap_val, kap_val, exponentWeight_weyl_invariant]
def twistInvariantsEquiv (d : 𝒬.I n → Oˣ) (x : Fin q → Oˣ) : 𝒬.WeylInvariantLevelRing J n ≃+* 𝒬.WeylInvariantLevelRing J n where
  toFun r := ⟨twistRingEquiv₃ 𝒬 J n d x r.1, fun w => by
    show w • rhoH 𝒬 J n d x r.1 = rhoH 𝒬 J n d x r.1; rw [← rho_w]; exact congrArg _ (r.2 w)⟩
  invFun r := ⟨(twistRingEquiv₃ 𝒬 J n d x).symm r.1, fun w => by
    show w • rhoH 𝒬 J n (fun i => (d i)⁻¹) (fun i => (x i)⁻¹) r.1 = rhoH 𝒬 J n (fun i => (d i)⁻¹) (fun i => (x i)⁻¹) r.1
    rw [← rho_w]; exact congrArg _ (r.2 w)⟩
  left_inv r := Subtype.ext ((twistRingEquiv₃ 𝒬 J n d x).symm_apply_apply r.1)
  right_inv r := Subtype.ext ((twistRingEquiv₃ 𝒬 J n d x).apply_symm_apply r.1)
  map_mul' r r' := Subtype.ext (map_mul (twistRingEquiv₃ 𝒬 J n d x) r.1 r'.1)
  map_add' r r' := Subtype.ext (map_add (twistRingEquiv₃ 𝒬 J n d x) r.1 r'.1)
theorem twistInvariantsEquiv_val (r : 𝒬.WeylInvariantLevelRing J n) : InvariantRing.val _ _ (twistInvariantsEquiv 𝒬 J n d x r) = twistRingEquiv₃ 𝒬 J n d x (InvariantRing.val _ _ r) := rfl
end TwistOnInvariants
end IntegralDuality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open ChangeOfWeight MvPolynomial Classicality CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi diamondElementPi piQ)
open scoped Classical

namespace IntegralDuality
namespace TwistSemilinearity
open VariableScaling TwistOnInvariants
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 𝒞' : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

def mulZ (ψ : Z → Oˣ) (n : ℕ) (X : ModuleCat.{0} A) (f : Z → CoefficientReduction Λ J n X) : Z → CoefficientReduction Λ J n X :=
  fun z => oS (O := O) (Λ := Λ) J n (ψ z : O) • f z
theorem e_o (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x) (z : Z) :
    e n X (𝒬.o J n a • x) z = Ideal.Quotient.mk (J ^ Λ.κ n) a • e n X x z := by
  rw [← hC.s n, ← 𝒞.smul n X a x]
  refine (hC.nat n (ModuleCat.ofHom (a • LinearMap.id)) x z).trans ?_
  induction e n X x z using Submodule.Quotient.induction_on with
  | H v => rfl
variable (hC : IsC 𝒬 J Γ Z 𝒞 e) (hC' : IsC 𝒬 J Γ Z 𝒞' e') (ψ : Z → Oˣ)
  (hk : ∀ n, ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, ψ (k • z) = ψ z)
include hC hC' hk
theorem mulZ_mem (n : ℕ) (X : ModuleCat.{0} A) (x) : mulZ ψ n X (e n X x) ∈ Set.range (e' n X) :=
  (hC'.rng n X _).2 fun k hk' z => by
    show oS (O := O) (Λ := Λ) J n (ψ (k • z) : O) • e n X x (k • z) = oS (O := O) (Λ := Λ) J n (ψ z : O) • e n X x z
    rw [hk n k hk' z, (hC.rng n X (e n X x)).1 ⟨x, rfl⟩ k hk' z]
def pointwiseMulFun (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) : ((𝒞'.F n).obj X).V := (mulZ_mem hC hC' ψ hk n X x).choose
theorem pointwiseMulFun_val (n : ℕ) (X : ModuleCat.{0} A) (x) : e' n X (pointwiseMulFun hC hC' ψ hk n X x) = mulZ ψ n X (e n X x) :=
  (mulZ_mem hC hC' ψ hk n X x).choose_spec
def pointwiseMulHom (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((𝒞'.F n).obj X).V where
  toFun := pointwiseMulFun hC hC' ψ hk n X
  map_zero' := hC'.inj n X (by rw [pointwiseMulFun_val, map_zero, map_zero]; funext z; simp [mulZ])
  map_add' x y := hC'.inj n X (by rw [pointwiseMulFun_val, map_add, map_add, pointwiseMulFun_val, pointwiseMulFun_val]; funext z; simp [mulZ, smul_add])
theorem pointwiseMulHom_val (n : ℕ) (X : ModuleCat.{0} A) (x) (z : Z) :
    e' n X (pointwiseMulHom hC hC' ψ hk n X x) z = oS (O := O) (Λ := Λ) J n (ψ z : O) • e n X x z :=
  congrFun (pointwiseMulFun_val hC hC' ψ hk n X x) z
theorem pointwiseMulHom_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x) :
    pointwiseMulHom hC hC' ψ hk n Y (((𝒞.F n).map f).hom x) = ((𝒞'.F n).map f).hom (pointwiseMulHom hC hC' ψ hk n X x) :=
  hC'.inj n Y (funext fun z => by
    rw [pointwiseMulHom_val, hC.nat, hC'.nat, pointwiseMulHom_val]
    exact (map_smul ((moduleReductionFunctor (J ^ Λ.κ n)).map f).hom _ _).symm)
theorem pointwiseMulHom_rho (φ : Γ → Oˣ) (hΓ : ∀ γ z, ψ (γ⁻¹ • z) = φ γ * ψ z) (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (x) :
    pointwiseMulHom hC hC' ψ hk n X (((𝒞.F n).obj X).ρ γ x) =
      𝒬.o J n (algebraMap O A ((φ γ)⁻¹ : Oˣ)) • ((𝒞'.F n).obj X).ρ γ (pointwiseMulHom hC hC' ψ hk n X x) :=
  hC'.inj n X (funext fun z => by
    rw [pointwiseMulHom_val, hC.act, e_o hC', hC'.act, pointwiseMulHom_val, hΓ, smul_smul]
    congr 1
    simp only [oS, RingHom.comp_apply, ← map_mul, ← Units.val_mul, inv_mul_cancel_left])
theorem pointwiseMulHom_scalar_smul (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x) :
    pointwiseMulHom hC hC' ψ hk n X (𝒬.o J n a • x) = 𝒬.o J n a • pointwiseMulHom hC hC' ψ hk n X x :=
  hC'.inj n X (funext fun z => by rw [pointwiseMulHom_val, e_o hC, e_o hC', pointwiseMulHom_val, smul_comm])
end TwistSemilinearity
end IntegralDuality

open ChangeOfWeight MvPolynomial Classicality CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi diamondElementPi piQ)
open scoped Classical

namespace IntegralDuality
namespace TwistSemilinearity
open VariableScaling TwistOnInvariants TwistSemilinearity
def pT {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ) (y : PlaceRankIndex q m) : 𝒬.R J n :=
  ∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n)
theorem firstS_succ {m : ℕ} (a : Fin m) : TameTaylorWilesSystems.firstS m (a.val + 1) = insert a (TameTaylorWilesSystems.firstS m a.val) := by
  ext b; simp [TameTaylorWilesSystems.firstS, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, Fin.ext_iff, or_comm]
def qU {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
    {A : Type} [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (n : ℕ) (i : Fin q) (j : ℕ) : (𝒬.R J n)ˣ := ∏ k ∈ TameTaylorWilesSystems.firstS m j, 𝒬.t J n (i, k)
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 𝒞' : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (hC' : IsC 𝒬 J Γ Z 𝒞' e') (ψ : Z → Oˣ)
  (hk : ∀ n, ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, ψ (k • z) = ψ z) (n : ℕ)
include hC hC' hk
theorem mk_algebraMap_mul_oS (u v : Oˣ) : Ideal.Quotient.mk (J ^ Λ.κ n) (algebraMap O A (u : O)) * oS (O := O) (Λ := Λ) J n (v : O) =
    oS (O := O) (Λ := Λ) J n ((u * v : Oˣ) : O) := by
  simp only [oS, RingHom.comp_apply, Units.val_mul, map_mul]
theorem pointwiseMulHom_op_smul (d : 𝒬.I n → Oˣ) (hO : ∀ i, ∀ h ∈ 𝒬.X n i, ∀ z, ψ (h⁻¹ • z) = (d i)⁻¹ * ψ z) (X : ModuleCat.{0} A) (i : 𝒬.I n) (x) :
    pointwiseMulHom hC hC' ψ hk n X (𝒬.op J n i • x) = (𝒬.o J n (algebraMap O A (d i : O)) * 𝒬.op J n i) • pointwiseMulHom hC hC' ψ hk n X x :=
  hC'.inj n X (funext fun z => by
    rw [pointwiseMulHom_val, hC.operatorDatum, mul_smul, e_o hC', hC'.operatorDatum, Multiset.smul_sum, Multiset.smul_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun h hh => ?_
    simp only [Function.comp_apply, pointwiseMulHom_val, hO i h hh z, smul_smul, mk_algebraMap_mul_oS hC hC' ψ hk n, mul_inv_cancel_left])
theorem pointwiseMulHom_diamond_smul (hD : ∀ y z, ψ (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z) = ψ z) (X : ModuleCat.{0} A) (y : PlaceRankIndex q m) (x) :
    pointwiseMulHom hC hC' ψ hk n X ((𝒬.δ J n y : 𝒬.R J n) • x) = (𝒬.δ J n y : 𝒬.R J n) • pointwiseMulHom hC hC' ψ hk n X x :=
  hC'.inj n X (funext fun z => by rw [pointwiseMulHom_val, hC.dia, hC'.dia, pointwiseMulHom_val, hD])
theorem pointwiseMulHom_pT_smul (x₀ : Fin q → Oˣ) (hU : ∀ (y : PlaceRankIndex q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
      (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y → ∀ h ∈ Y, ∀ z, ψ (h⁻¹ • z) = x₀ y.1 ^ (TameTaylorWilesSystems.firstS m (y.2.val + 1)).card * ψ z)
    (X : ModuleCat.{0} A) (y : PlaceRankIndex q m) (x) :
    pointwiseMulHom hC hC' ψ hk n X (pT 𝒬 J n y • x) =
      (𝒬.o J n (algebraMap O A ((x₀ y.1 ^ (TameTaylorWilesSystems.firstS m (y.2.val + 1)).card)⁻¹ : Oˣ)) * pT 𝒬 J n y) • pointwiseMulHom hC hC' ψ hk n X x := by
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  refine hC'.inj n X (funext fun z => ?_)
  rw [pointwiseMulHom_val, pT, hC.upOperator n X y x z Y hY, mul_smul, e_o hC', hC'.upOperator n X y _ z Y hY, Multiset.smul_sum, Multiset.smul_sum,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun h hh => ?_
  simp only [Function.comp_apply, pointwiseMulHom_val, hU y Y hY h hh z, smul_smul, mk_algebraMap_mul_oS hC hC' ψ hk n, inv_mul_cancel_left]
section lin
variable (ρ : 𝒬.R J n →+* 𝒬.R J n)
def IsSemilinearAlong (r : 𝒬.R J n) : Prop := ∀ X x, pointwiseMulHom hC hC' ψ hk n X (r • x) = ρ r • pointwiseMulHom hC hC' ψ hk n X x
theorem sl_mul {r s : 𝒬.R J n} (hr : IsSemilinearAlong hC hC' ψ hk n ρ r) (hs : IsSemilinearAlong hC hC' ψ hk n ρ s) : IsSemilinearAlong hC hC' ψ hk n ρ (r * s) :=
  fun X x => by rw [mul_smul, hr, hs, map_mul, mul_smul]
theorem sl_add {r s : 𝒬.R J n} (hr : IsSemilinearAlong hC hC' ψ hk n ρ r) (hs : IsSemilinearAlong hC hC' ψ hk n ρ s) : IsSemilinearAlong hC hC' ψ hk n ρ (r + s) :=
  fun X x => by rw [add_smul, map_add, hr, hs, map_add, add_smul]
theorem sl_inv (u : (𝒬.R J n)ˣ) (hu : IsSemilinearAlong hC hC' ψ hk n ρ u.val) : IsSemilinearAlong hC hC' ψ hk n ρ (u⁻¹ : (𝒬.R J n)ˣ).val := fun X x => by
  have h := hu X ((u⁻¹ : (𝒬.R J n)ˣ).val • x)
  rw [smul_smul, Units.mul_inv, one_smul] at h
  have e : ρ (u⁻¹ : (𝒬.R J n)ˣ).val * ρ u.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [h, smul_smul, e, one_smul]
theorem sl_o (hρo : ∀ a, ρ (𝒬.o J n a) = 𝒬.o J n a) (a : A) : IsSemilinearAlong hC hC' ψ hk n ρ (𝒬.o J n a) := fun X x => by
  rw [pointwiseMulHom_scalar_smul, hρo]
theorem sl_alg (hρo : ∀ a, ρ (𝒬.o J n a) = 𝒬.o J n a) (d : 𝒬.I n → Oˣ)
    (hρp : ∀ i, ρ (𝒬.op J n i) = 𝒬.o J n (algebraMap O A (d i : O)) * 𝒬.op J n i)
    (hO : ∀ i, ∀ h ∈ 𝒬.X n i, ∀ z, ψ (h⁻¹ • z) = (d i)⁻¹ * ψ z) (c : 𝒬.T J n) :
    IsSemilinearAlong hC hC' ψ hk n ρ (algebraMap (𝒬.T J n) (𝒬.R J n) c) := by
  induction c using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact sl_o hC hC' ψ hk n ρ hρo a
  | add p p' hp hp' => rw [map_add]; exact sl_add hC hC' ψ hk n ρ hp hp'
  | mul_X p i hp =>
    rw [map_mul]
    refine sl_mul hC hC' ψ hk n ρ hp fun X x => ?_
    show pointwiseMulHom hC hC' ψ hk n X (𝒬.op J n i • x) = ρ (𝒬.op J n i) • _
    rw [pointwiseMulHom_op_smul hC hC' ψ hk n d hO, hρp]
end lin
section all
variable (ρ : 𝒬.R J n →+* 𝒬.R J n) (x₀ : Fin q → Oˣ)
  (hρt : ∀ y, ρ (𝒬.t J n y) = 𝒬.o J n (algebraMap O A ((x₀ y.1)⁻¹ : Oˣ)) * 𝒬.t J n y)
  (hU : ∀ (y : PlaceRankIndex q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
      (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y → ∀ h ∈ Y, ∀ z, ψ (h⁻¹ • z) = x₀ y.1 ^ (TameTaylorWilesSystems.firstS m (y.2.val + 1)).card * ψ z)
include hρt hU
theorem rho_pT (y : PlaceRankIndex q m) : ρ (pT 𝒬 J n y) = 𝒬.o J n (algebraMap O A ((x₀ y.1 ^ (TameTaylorWilesSystems.firstS m (y.2.val + 1)).card)⁻¹ : Oˣ)) * pT 𝒬 J n y := by
  rw [pT, map_prod, Finset.prod_congr rfl fun i _ => hρt (y.1, i), Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  rw [← map_pow, ← map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
theorem sl_pT (y : PlaceRankIndex q m) : IsSemilinearAlong hC hC' ψ hk n ρ (pT 𝒬 J n y) := fun X x => by
  rw [pointwiseMulHom_pT_smul hC hC' ψ hk n x₀ hU, rho_pT hC hC' ψ hk n ρ x₀ hρt hU]
theorem semilinear_qU (i : Fin q) (j : ℕ) (hj : j ≤ m) : IsSemilinearAlong hC hC' ψ hk n ρ (qU 𝒬 J n i j).val := by
  cases j with
  | zero => intro X x; simp [qU, TameTaylorWilesSystems.firstS]
  | succ j =>
    have h := sl_pT hC hC' ψ hk n ρ x₀ hρt hU (i, ⟨j, hj⟩)
    rwa [pT, ← Units.coe_prod] at h
theorem sl_t (z : PlaceRankIndex q m) : IsSemilinearAlong hC hC' ψ hk n ρ (𝒬.t J n z : 𝒬.R J n) := by
  have e : 𝒬.t J n z = qU 𝒬 J n z.1 (z.2.val + 1) * (qU 𝒬 J n z.1 z.2.val)⁻¹ := by
    rw [show qU 𝒬 J n z.1 (z.2.val + 1) = 𝒬.t J n z * qU 𝒬 J n z.1 z.2.val from by
      rw [qU, qU, firstS_succ, Finset.prod_insert (by simp [TameTaylorWilesSystems.firstS])], mul_inv_cancel_right]
  rw [e, Units.val_mul]
  exact sl_mul hC hC' ψ hk n ρ (semilinear_qU hC hC' ψ hk n ρ x₀ hρt hU _ _ z.2.isLt)
    (sl_inv hC hC' ψ hk n ρ _ (semilinear_qU hC hC' ψ hk n ρ x₀ hρt hU _ _ z.2.isLt.le))
theorem sl_all [NeZero (l ^ n)] (hρo : ∀ a, ρ (𝒬.o J n a) = 𝒬.o J n a) (hρd : ∀ y, ρ (𝒬.δ J n y) = 𝒬.δ J n y)
    (d : 𝒬.I n → Oˣ) (hρp : ∀ i, ρ (𝒬.op J n i) = 𝒬.o J n (algebraMap O A (d i : O)) * 𝒬.op J n i)
    (hO : ∀ i, ∀ h ∈ 𝒬.X n i, ∀ z, ψ (h⁻¹ • z) = (d i)⁻¹ * ψ z)
    (hD : ∀ y z, ψ (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z) = ψ z) (r : 𝒬.R J n) : IsSemilinearAlong hC hC' ψ hk n ρ r := by
  let S : Subalgebra (𝒬.T J n) (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) :=
    { carrier := {r | IsSemilinearAlong hC hC' ψ hk n ρ r}
      mul_mem' := fun hr hs => sl_mul hC hC' ψ hk n ρ hr hs
      add_mem' := fun hr hs => sl_add hC hC' ψ hk n ρ hr hs
      algebraMap_mem' := fun c => sl_alg hC hC' ψ hk n ρ hρo d hρp hO c }
  have htop := NormFunctor.DiamondLaurentRing.sub_top S (fun z X x => by
      show pointwiseMulHom hC hC' ψ hk n X ((𝒬.δ J n z : 𝒬.R J n) • x) = ρ (𝒬.δ J n z) • _
      rw [pointwiseMulHom_diamond_smul hC hC' ψ hk n hD, hρd])
    (fun z => sl_t hC hC' ψ hk n ρ x₀ hρt hU z) (fun z => sl_inv hC hC' ψ hk n ρ _ (sl_t hC hC' ψ hk n ρ x₀ hρt hU z))
  have hr : ∀ r' : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n), r' ∈ S := fun r' => by rw [htop]; exact Algebra.mem_top
  exact hr r
end all
end TwistSemilinearity
end IntegralDuality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open ChangeOfWeight MvPolynomial Classicality CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi diamondElementPi piQ permElementPi diamondEliminationIdeal)
open scoped Classical

namespace IntegralDuality
namespace TwistMapsInverse
open VariableScaling TwistOnInvariants TwistSemilinearity TwistSemilinearity
section cls
variable {F A Γ ℋ Z : Type} [Field F] [NumberField F] [CommRing A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
theorem key {X : ModuleCat.{0} A} {Φ : ∀ G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ, (((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V → Prop}
    (hΦ : ∀ hT, Φ (𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) (P n))) hT) :
    ∀ G (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) (P n))) hT, Φ G hT := by
  rintro G rfl hT; exact hΦ hT
theorem clsE_add (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) : eliminationClass h n X (x + y) = eliminationClass h n X x + eliminationClass h n X y :=
  key n (Φ := fun G hT => cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y))
    (fun hT => rfl) _ (h.F n) _
theorem clsE_smul (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x : ((𝒞.F n).obj X).V) : eliminationClass h n X (r • x) = r • eliminationClass h n X x :=
  key n (Φ := fun G hT => cast hT (Submodule.Quotient.mk (r • x)) = r • cast hT (Submodule.Quotient.mk x)) (fun hT => rfl) _ (h.F n) _
theorem clsE_equivariant (X : ModuleCat.{0} A) (γ : Γ) (x : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (((𝒞.F n).obj X).ρ γ x) = ((ℰ.F n).obj X).ρ γ (eliminationClass h n X x) :=
  key n (Φ := fun G hT => cast hT (Submodule.Quotient.mk (((𝒞.F n).obj X).ρ γ x)) = (G.obj X).ρ γ (cast hT (Submodule.Quotient.mk x)))
    (fun hT => rfl) _ (h.F n) _
theorem clsE_eq_zero_iff (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) : eliminationClass h n X x = 0 ↔ x ∈ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) :=
  key n (Φ := fun G hT => cast hT (Submodule.Quotient.mk x) = 0 ↔ x ∈ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V))
    (fun hT => by
      show Submodule.Quotient.mk x = (0 : ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) ↔ _
      exact Submodule.Quotient.mk_eq_zero _) _ (h.F n) _
theorem clsE_surjective₂ (X : ModuleCat.{0} A) (y : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass h n X x = y :=
  key n (Φ := fun G hT => ∀ y : (G.obj X).V, ∃ x, cast hT (Submodule.Quotient.mk x) = y)
    (fun hT y => ⟨(Submodule.Quotient.mk_surjective ((diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) (show ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) from y)).choose,
      (Submodule.Quotient.mk_surjective ((diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) (show ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) from y)).choose_spec⟩) _ (h.F n) _ y
theorem clsE_naturality {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x : ((𝒞.F n).obj X).V) :
    eliminationClass h n Y (((𝒞.F n).map f).hom x) = ((ℰ.F n).map f).hom (eliminationClass h n X x) := by
  have k : ∀ G (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) (P n))) (hX : (((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V)
      (hY : (((𝒞.F n).obj Y).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj Y).V)) = (G.obj Y).V),
      cast hY (Submodule.Quotient.mk (((𝒞.F n).map f).hom x)) = (G.map f).hom (cast hX (Submodule.Quotient.mk x)) := by
    rintro G rfl hX hY; rfl
  exact k _ (h.F n) _ _
end cls
section tw
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
structure TwistHypotheses (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (ψ : Z → Oˣ) (ρ : ∀ n, 𝒬.R J n →+* 𝒬.R J n) (d : ∀ n, 𝒬.I n → Oˣ)
    (x₀ : ℕ → Fin q → Oˣ) (φ : Γ → Oˣ) : Prop where
  k : ∀ n, ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, ψ (k • z) = ψ z
  op : ∀ n i, ∀ h ∈ 𝒬.X n i, ∀ z, ψ (h⁻¹ • z) = (d n i)⁻¹ * ψ z
  diamondInvariant : ∀ n y z, ψ (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z) = ψ z
  upOperator : ∀ n (y : PlaceRankIndex q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y →
    ∀ h ∈ Y, ∀ z, ψ (h⁻¹ • z) = x₀ n y.1 ^ (TameTaylorWilesSystems.firstS m (y.2.val + 1)).card * ψ z
  weylOperator₃ : ∀ n (σ : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) Y → ∀ h ∈ Y, ∀ z, ψ (h⁻¹ • z) = ψ z
  gam : ∀ γ z, ψ (γ⁻¹ • z) = φ γ * ψ z
  ro : ∀ n a, ρ n (𝒬.o J n a) = 𝒬.o J n a
  rd : ∀ n y, ρ n (𝒬.δ J n y) = 𝒬.δ J n y
  rt : ∀ n y, ρ n (𝒬.t J n y) = 𝒬.o J n (algebraMap O A ((x₀ n y.1)⁻¹ : Oˣ)) * 𝒬.t J n y
  rp : ∀ n i, ρ n (𝒬.op J n i) = 𝒬.o J n (algebraMap O A (d n i : O)) * 𝒬.op J n i
  rw : ∀ n (w : NormFunctor.WQ q m) r, ρ n (w • r) = w • ρ n r
variable {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {ψ : Z → Oˣ} {ρ : ∀ n, 𝒬.R J n →+* 𝒬.R J n} {d : ∀ n, 𝒬.I n → Oˣ}
  {x₀ : ℕ → Fin q → Oˣ} {φ : Γ → Oˣ} {O' : Type} [CommRing O'] [Algebra O' A] {h : ℕ} {η : Fin h → A}
  {c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ Z η c') (H : TwistHypotheses 𝒬 J ψ ρ d x₀ φ)
def tC (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.𝒞.F n).obj X).V →+ ((Pk'.𝒞.F n).obj X).V := pointwiseMulHom Pk.hC Pk'.hC ψ H.k n X
theorem comparisonMap_val (n : ℕ) (X : ModuleCat.{0} A) (x) (z : Z) :
    Pk'.e n X (tC Pk Pk' H n X x) z = oS (O := O) (Λ := Λ) J n (ψ z : O) • Pk.e n X x z := pointwiseMulHom_val _ _ _ _ n X x z
theorem tC_semilinear [Fact l.Prime] (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x) :
    tC Pk Pk' H n X (r • x) = ρ n r • tC Pk Pk' H n X x := by
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact sl_all Pk.hC Pk'.hC ψ H.k n (ρ n) (x₀ n) (H.rt n) (H.upOperator n) (H.ro n) (H.rd n) (d n) (H.rp n) (H.op n) (H.diamondInvariant n) r X x
theorem tC_mem_elimI_smul_top₂ [Fact l.Prime] (hP : ∀ n z, ρ n (𝒬.P J η c n z) = 𝒬.P J η c' n z) (n : ℕ) (X : ModuleCat.{0} A) (w)
    (hw : w ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V)) :
    tC Pk Pk' H n X w ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c' n) • ⊤ : Submodule (𝒬.R J n) ((Pk'.𝒞.F n).obj X).V) := by
  have key : ∀ r ∈ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n), ∀ v, tC Pk Pk' H n X (r • v) ∈
      (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c' n) • ⊤ : Submodule (𝒬.R J n) ((Pk'.𝒞.F n).obj X).V) := by
    intro r hr v
    rw [tC_semilinear]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Ideal.mem_comap]
    refine (Ideal.span_le.2 ?_) hr
    rintro _ ⟨y, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [map_sub, map_sub, map_one, H.rd, hP]
    exact Ideal.subset_span ⟨y, rfl⟩
  exact Submodule.smul_induction_on hw (fun r hr v _ => key r hr v) fun w w' h1 h2 => by rw [map_add]; exact add_mem h1 h2
end tw
section te
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {ψ : Z → Oˣ} {ρ : ∀ n, 𝒬.R J n →+* 𝒬.R J n} {d : ∀ n, 𝒬.I n → Oˣ}
  {x₀ : ℕ → Fin q → Oˣ} {φ : Γ → Oˣ} {O' : Type} [CommRing O'] [Algebra O' A] {h : ℕ} {η : Fin h → A}
  {c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ Z η c') (H : TwistHypotheses 𝒬 J ψ ρ d x₀ φ) [Fact l.Prime]
  (hP : ∀ n z, ρ n (𝒬.P J η c n z) = 𝒬.P J η c' n z)
def classMapHom {c₁ : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m} (Pk : CochainPackage 𝒬 J Γ Z η c₁) (n : ℕ) (X : ModuleCat.{0} A) :
    ((Pk.𝒞.F n).obj X).V →+ ((Pk.ℰ.F n).obj X).V := AddMonoidHom.mk' (eliminationClass Pk.hE n X) (clsE_add Pk.hE n X)
def tE (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.ℰ.F n).obj X).V →+ ((Pk'.ℰ.F n).obj X).V :=
  AddMonoidHom.liftOfRightInverse (classMapHom Pk n X) _ (Function.rightInverse_surjInv (clsE_surjective₂ Pk.hE n X))
    ⟨(classMapHom Pk' n X).comp (tC Pk Pk' H n X), fun w hw => by
      rw [AddMonoidHom.mem_ker] at hw ⊢
      exact (clsE_eq_zero_iff Pk'.hE n X _).2 (tC_mem_elimI_smul_top₂ Pk Pk' H hP n X w ((clsE_eq_zero_iff Pk.hE n X w).1 hw))⟩
theorem tE_clsE₂ (n : ℕ) (X : ModuleCat.{0} A) (x) : tE Pk Pk' H hP n X (eliminationClass Pk.hE n X x) = eliminationClass Pk'.hE n X (tC Pk Pk' H n X x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
theorem tE_semilinear (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (v) : tE Pk Pk' H hP n X (r • v) = ρ n r • tE Pk Pk' H hP n X v := by
  obtain ⟨x, rfl⟩ := clsE_surjective₂ Pk.hE n X v
  rw [← clsE_smul, tE_clsE₂, tE_clsE₂, tC_semilinear, clsE_smul]
theorem tE_naturality₃ (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tE Pk Pk' H hP n Y (((Pk.ℰ.F n).map f).hom v) = ((Pk'.ℰ.F n).map f).hom (tE Pk Pk' H hP n X v) := by
  obtain ⟨x, rfl⟩ := clsE_surjective₂ Pk.hE n X v
  rw [← clsE_naturality, tE_clsE₂, tE_clsE₂, tC, tC, pointwiseMulHom_naturality, clsE_naturality]
theorem tE_twisted_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) : tE Pk Pk' H hP n X (((Pk.ℰ.F n).obj X).ρ γ v) =
    𝒬.o J n (algebraMap O A ((φ γ)⁻¹ : Oˣ)) • ((Pk'.ℰ.F n).obj X).ρ γ (tE Pk Pk' H hP n X v) := by
  obtain ⟨x, rfl⟩ := clsE_surjective₂ Pk.hE n X v
  rw [← clsE_equivariant, tE_clsE₂, tE_clsE₂]
  simp only [tC]
  rw [pointwiseMulHom_rho _ _ _ _ φ H.gam, clsE_smul, clsE_equivariant]
theorem tE_weyl_equivariant (n : ℕ) (σ : NormFunctor.WQ q m) (X : ModuleCat.{0} A) (v) :
    tE Pk Pk' H hP n X (Pk.s n σ X v) = Pk'.s n σ X (tE Pk Pk' H hP n X v) := by
  obtain ⟨x, rfl⟩ := clsE_surjective₂ Pk.hE n X v
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  obtain ⟨x', hx'⟩ := (Pk.hC.rng n X fun z => (Y.map fun h => Pk.e n X x (h⁻¹ • z)).sum).2 fun k hk z =>
    NormFunctor.InjectiveEmbeddingTransfer.double_coset_sum_invariant (𝒬.D n) _ ((NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ) _ Y hY _ ((Pk.hC.rng n X _).1 ⟨x, rfl⟩) k hk z
  rw [Pk.weylOperator₃ n σ X x x' Y hY (fun z => congrFun hx' z), tE_clsE₂, tE_clsE₂]
  refine (Pk'.weylOperator₃ n σ X _ _ Y hY fun z => ?_).symm
  rw [comparisonMap_val, congrFun hx' z, Multiset.smul_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun h hh => ?_
  rw [Function.comp_apply, comparisonMap_val, H.weylOperator₃ n σ Y hY h hh z]
end te
end TwistMapsInverse
end IntegralDuality

open ChangeOfWeight MvPolynomial Classicality CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi diamondElementPi piQ permElementPi diamondEliminationIdeal)
open scoped Classical

namespace IntegralDuality
namespace TwistMapsInverse
open VariableScaling TwistOnInvariants TwistSemilinearity TwistSemilinearity TwistMapsInverse
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {ψ : Z → Oˣ} {ρ : ∀ n, 𝒬.R J n →+* 𝒬.R J n} {d : ∀ n, 𝒬.I n → Oˣ}
  {x₀ : ℕ → Fin q → Oˣ} {φ : Γ → Oˣ} {O' : Type} [CommRing O'] [Algebra O' A] {h : ℕ} {η : Fin h → A}
  {c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ Z η c') (H : TwistHypotheses 𝒬 J ψ ρ d x₀ φ) [Fact l.Prime]
  (hP : ∀ n z, ρ n (𝒬.P J η c n z) = 𝒬.P J η c' n z)
theorem exD (n : ℕ) (X : ModuleCat.{0} A) (v : ((Pk.𝒟.F n).obj X).V) : ∃ v', Pk'.i n X v' = tE Pk Pk' H hP n X (Pk.i n X v) := by
  obtain ⟨x, hx⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨v', hv'⟩ := (Pk'.hD.rng n X _).2 ⟨tE Pk Pk' H hP n X x, rfl⟩
  refine ⟨v', hv'.trans ?_⟩
  rw [← hx, map_sum]
  exact Finset.sum_congr rfl fun w _ => (tE_weyl_equivariant Pk Pk' H hP n w X x).symm
def tD (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.𝒟.F n).obj X).V →+ ((Pk'.𝒟.F n).obj X).V where
  toFun v := (exD Pk Pk' H hP n X v).choose
  map_zero' := Pk'.hD.inj n X (by rw [(exD Pk Pk' H hP n X 0).choose_spec, map_zero, map_zero, map_zero])
  map_add' v w := Pk'.hD.inj n X (by
    rw [(exD Pk Pk' H hP n X _).choose_spec, map_add, map_add, map_add, (exD Pk Pk' H hP n X _).choose_spec,
      (exD Pk Pk' H hP n X _).choose_spec])
theorem i_tD_eq_tE_i₂ (n : ℕ) (X : ModuleCat.{0} A) (v) : Pk'.i n X (tD Pk Pk' H hP n X v) = tE Pk Pk' H hP n X (Pk.i n X v) :=
  (exD Pk Pk' H hP n X v).choose_spec
theorem tD_smul (n : ℕ) (X : ModuleCat.{0} A) (r r' : 𝒬.WeylInvariantLevelRing J n) (hr : InvariantRing.val _ _ r' = ρ n (InvariantRing.val _ _ r)) (v) :
    tD Pk Pk' H hP n X (r • v) = r' • tD Pk Pk' H hP n X v :=
  Pk'.hD.inj n X (by rw [i_tD_eq_tE_i₂, Pk.hD.lin, tE_semilinear, Pk'.hD.lin, i_tD_eq_tE_i₂, hr])
theorem tD_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tD Pk Pk' H hP n Y (((Pk.𝒟.F n).map f).hom v) = ((Pk'.𝒟.F n).map f).hom (tD Pk Pk' H hP n X v) :=
  Pk'.hD.inj n Y (by rw [i_tD_eq_tE_i₂, Pk.hD.nat, tE_naturality₃, Pk'.hD.nat, i_tD_eq_tE_i₂])
theorem tD_rho_eq_smul_rho (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) : tD Pk Pk' H hP n X (((Pk.𝒟.F n).obj X).ρ γ v) =
    Pk'.𝒟.s n (algebraMap O A ((φ γ)⁻¹ : Oˣ)) • ((Pk'.𝒟.F n).obj X).ρ γ (tD Pk Pk' H hP n X v) :=
  Pk'.hD.inj n X (by
    rw [i_tD_eq_tE_i₂, Pk.hD.rho, tE_twisted_equivariant, Pk'.hD.lin, Pk'.hD.rho, i_tD_eq_tE_i₂, Pk'.hD.hs, Pk'.hE.s, Pk'.hC.s])
section inv
variable {ψ' : Z → Oˣ} {ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J n} {d' : ∀ n, 𝒬.I n → Oˣ} {x₀' : ℕ → Fin q → Oˣ} {φ' : Γ → Oˣ}
  (H' : TwistHypotheses 𝒬 J ψ' ρ' d' x₀' φ') (hP' : ∀ n z, ρ' n (𝒬.P J η c' n z) = 𝒬.P J η c n z) (hψ : ∀ z, ψ' z * ψ z = 1)
include hψ
theorem tC_left_inverse (n : ℕ) (X : ModuleCat.{0} A) (x) : tC Pk' Pk H' n X (tC Pk Pk' H n X x) = x :=
  Pk.hC.inj n X (funext fun z => by
    rw [comparisonMap_val, comparisonMap_val, smul_smul, ← map_mul, ← Units.val_mul, hψ, Units.val_one, map_one, one_smul])
theorem tE_left_inverse (n : ℕ) (X : ModuleCat.{0} A) (v) : tE Pk' Pk H' hP' n X (tE Pk Pk' H hP n X v) = v := by
  obtain ⟨x, rfl⟩ := clsE_surjective₂ Pk.hE n X v
  rw [tE_clsE₂, tE_clsE₂, tC_left_inverse Pk Pk' H H' hψ]
theorem tD_left_inverse (n : ℕ) (X : ModuleCat.{0} A) (v) : tD Pk' Pk H' hP' n X (tD Pk Pk' H hP n X v) = v :=
  Pk.hD.inj n X (by rw [i_tD_eq_tE_i₂, i_tD_eq_tE_i₂, tE_left_inverse Pk Pk' H hP H' hP' hψ])
end inv
end TwistMapsInverse
end IntegralDuality
end
end
