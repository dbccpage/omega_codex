import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.KunnethLinearAlgebra
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{0}} {d : ℕ}

namespace KunnethInjective

open EtaleCohomologyTheory TensorProduct

def exteriorProductZModPow (p₁ p₂ : Z ⟶ X) (n : ℕ) {i k : ℕ} (h : i + i = k) : TorsionEtaleCohomology ℓ X n i →ₗ[ℤ_[ℓ]] TorsionEtaleCohomology ℓ X n i →ₗ[ℤ_[ℓ]] TorsionEtaleCohomology ℓ Z n k :=
  (mulN k h).flip.compl₁₂ (ConstantSheafCohomology.pull p₁ (Zn ℓ n) i) (ConstantSheafCohomology.pull p₂ (Zn ℓ n) i)

theorem exteriorProductZModPow_apply (p₁ p₂ : Z ⟶ X) (n : ℕ) {i k : ℕ} (h : i + i = k) (x y : TorsionEtaleCohomology ℓ X n i) :
    exteriorProductZModPow p₁ p₂ n h x y = mulN k h (ConstantSheafCohomology.pull p₂ (Zn ℓ n) i y) (ConstantSheafCohomology.pull p₁ (Zn ℓ n) i x) := rfl

theorem levelCohomologyEquiv_exteriorProductZModPow (p₁ p₂ : Z ⟶ X) (n : ℕ) {i k : ℕ} (h : i + i = k) (x y : TorsionEtaleCohomology ℓ X n i) :
    levelCohomologyEquiv Z n k (exteriorProductZModPow p₁ p₂ n h x y) = box p₁ p₂ (levelCohomologyEquiv X n i x) (levelCohomologyEquiv X n i y) k (by omega) := by
  rw [exteriorProductZModPow_apply, levelCohomologyEquiv_mul, levelCohomologyEquiv_pull, levelCohomologyEquiv_pull]
  rfl

theorem reduction_exteriorProductZModPow (p₁ p₂ : Z ⟶ X) {n m : ℕ} (e : m ≤ n) {i k : ℕ} (h : i + i = k) (x y : TorsionEtaleCohomology ℓ X n i) :
    red Z e k (exteriorProductZModPow p₁ p₂ n h x y) = exteriorProductZModPow p₁ p₂ m h (red X e i x) (red X e i y) := by
  have pull : ∀ (p : Z ⟶ X) (x : TorsionEtaleCohomology ℓ X n i), red Z e i (ConstantSheafCohomology.pull p (Zn ℓ n) i x) = ConstantSheafCohomology.pull p (Zn ℓ m) i (red X e i x) :=
    fun p x => (ConstantSheafCohomology.pull_map p (Zn.r e) i x).symm
  rw [exteriorProductZModPow_apply, exteriorProductZModPow_apply, red_mul, pull, pull]

theorem pull_exteriorProductZModPow {p₁ p₂ : Z ⟶ X} {a : X ⟶ X} {a' : Z ⟶ Z} (h₁ : a' ≫ p₁ = p₁ ≫ a) (h₂ : a' ≫ p₂ = p₂ ≫ a) (n : ℕ) {i k : ℕ}
    (h : i + i = k) (x y : TorsionEtaleCohomology ℓ X n i) :
    ConstantSheafCohomology.pull a' (Zn ℓ n) k (exteriorProductZModPow p₁ p₂ n h x y) = exteriorProductZModPow p₁ p₂ n h (ConstantSheafCohomology.pull a (Zn ℓ n) i x) (ConstantSheafCohomology.pull a (Zn ℓ n) i y) := by
  have pull : ∀ p : Z ⟶ X, a' ≫ p = p ≫ a → ∀ x : TorsionEtaleCohomology ℓ X n i,
      ConstantSheafCohomology.pull a' (Zn ℓ n) i (ConstantSheafCohomology.pull p (Zn ℓ n) i x) = ConstantSheafCohomology.pull p (Zn ℓ n) i (ConstantSheafCohomology.pull a (Zn ℓ n) i x) := fun p hp x => by
    rw [← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, hp, ConstantSheafCohomology.pull_comp, LinearMap.comp_apply]
  rw [exteriorProductZModPow_apply, exteriorProductZModPow_apply, pull_mulN, pull p₁ h₁, pull p₂ h₂]

def exteriorProductPadicInt (p₁ p₂ : Z ⟶ X) {i k : ℕ} (h : i + i = k) : IntegralAdicCohomology ℓ X i →ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ X i →ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ Z k :=
  LinearMap.mk₂ ℤ_[ℓ]
    (fun x y => ⟨fun n => exteriorProductZModPow p₁ p₂ n h (x.1 n) (y.1 n), fun n m e => by rw [reduction_exteriorProductZModPow, x.2 n m e, y.2 n m e]⟩)
    (fun x x' y => Subtype.ext (funext fun n => LinearMap.congr_fun (map_add (exteriorProductZModPow p₁ p₂ n h) (x.1 n) (x'.1 n)) (y.1 n)))
    (fun c x y => Subtype.ext (funext fun n => LinearMap.congr_fun (map_smul (exteriorProductZModPow p₁ p₂ n h) c (x.1 n)) (y.1 n)))
    (fun x y y' => Subtype.ext (funext fun n => map_add (exteriorProductZModPow p₁ p₂ n h (x.1 n)) (y.1 n) (y'.1 n)))
    (fun c x y => Subtype.ext (funext fun n => map_smul (exteriorProductZModPow p₁ p₂ n h (x.1 n)) c (y.1 n)))

theorem exteriorProductPadicInt_apply (p₁ p₂ : Z ⟶ X) {i k : ℕ} (h : i + i = k) (x y : IntegralAdicCohomology ℓ X i) (n : ℕ) :
    (exteriorProductPadicInt p₁ p₂ h x y).1 n = exteriorProductZModPow p₁ p₂ n h (x.1 n) (y.1 n) := rfl

theorem pull_exteriorProductPadicInt {p₁ p₂ : Z ⟶ X} {a : X ⟶ X} {a' : Z ⟶ Z} (h₁ : a' ≫ p₁ = p₁ ≫ a) (h₂ : a' ≫ p₂ = p₂ ≫ a) {i k : ℕ}
    (h : i + i = k) (x y : IntegralAdicCohomology ℓ X i) :
    (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a' (Zn ℓ n) k) (exteriorProductPadicInt p₁ p₂ h x y) =
      exteriorProductPadicInt p₁ p₂ h ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a (Zn ℓ n) i) x) ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a (Zn ℓ n) i) y) := by
  refine Subtype.ext (funext fun n => ?_)
  rw [IntegralAdicCohomology.pull_apply, exteriorProductPadicInt_apply, exteriorProductPadicInt_apply, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, pull_exteriorProductZModPow h₁ h₂]

theorem exists_functional {f : X ⟶ Spec (.of Qb)} (hf : SP d f) {p₁ p₂ : Z ⟶ X} (square : IsPullback p₁ p₂ f f) (T : TrFam ℓ d)
    {i j k : ℕ} (h : i + i = k) (hj : i + j = 2 * d) (n : ℕ) (y y' : TorsionEtaleCohomology ℓ X (n + 1) j) :
    ∃ μ : TorsionEtaleCohomology ℓ Z (n + 1) k →+ ZMod (ℓ ^ (n + 1)), ∀ (x x' : TorsionEtaleCohomology ℓ X (n + 1) i) (s s' : ZMod (ℓ ^ (n + 1))),
      s = T.t f (n + 1) (mulN _ hj x y) → s' = T.t f (n + 1) (mulN _ hj x' y') → μ (exteriorProductZModPow p₁ p₂ (n + 1) h x x') = s * s' := by
  obtain ⟨t₀, perfect₀, ht₀⟩ := T.perf f hf n
  obtain ⟨t, perfect, ht⟩ : ∃ t : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) ((2 * d : ℕ) : ℤ) →ₗ[ZMod (ℓ ^ (n + 1))] ZMod (ℓ ^ (n + 1)),
      Perfect t ∧ ∀ x, t (levelCohomologyEquiv X (n + 1) (2 * d) x) = T.t f (n + 1) x := ⟨t₀, perfect₀, ht₀⟩
  obtain ⟨t', -, product, -⟩ := exists_perfect_prod' (natCast_Qb_ne_zero (l := ℓ)) (good_of_smoothProper (natCast_Qb_ne_zero (l := ℓ)).isUnit hf n) square
    (e := ((2 * d : ℕ) : ℤ)) (e' := ((4 * d : ℕ) : ℤ)) (by omega) (by omega) perfect
  have hk : k + 2 * j = 4 * d := by omega
  have hj' : j + j = 2 * j := by omega
  refine ⟨((((j : ℤ) * (i : ℤ)).negOnePow : ℤˣ) : ℤ) • (t'.toAddMonoidHom.comp ((levelCohomologyEquiv Z (n + 1) (4 * d)).toAddMonoidHom.comp
    ((mulN (4 * d) hk).flip (exteriorProductZModPow p₁ p₂ (n + 1) hj' y y')).toAddMonoidHom)), fun x x' s s' hs hs' => ?_⟩
  change ((((j : ℤ) * (i : ℤ)).negOnePow : ℤˣ) : ℤ) • t' (levelCohomologyEquiv Z (n + 1) (4 * d)
    (mulN (4 * d) hk (exteriorProductZModPow p₁ p₂ (n + 1) h x x') (exteriorProductZModPow p₁ p₂ (n + 1) hj' y y'))) = s * s'
  rw [levelCohomologyEquiv_mul, levelCohomologyEquiv_exteriorProductZModPow, levelCohomologyEquiv_exteriorProductZModPow, box_mul (k₁ := ((2 * d : ℕ) : ℤ)) (k₂ := ((2 * d : ℕ) : ℤ)) p₁ p₂ _ _ _ _ _ _
    (by omega) (by omega) (by omega), Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul, product, ← levelCohomologyEquiv_mul hj, ← levelCohomologyEquiv_mul hj, hs.trans (ht _).symm, hs'.trans (ht _).symm]

theorem injective_lift_exteriorProductPadicInt {f : X ⟶ Spec (.of Qb)} (hf : SP d f) {p₁ p₂ : Z ⟶ X} (square : IsPullback p₁ p₂ f f) {i k : ℕ}
    (h : i + i = k) : Function.Injective (TensorProduct.lift (LinearMap.BilinMap.baseChange ℚ_[ℓ] (exteriorProductPadicInt (ℓ := ℓ) p₁ p₂ h))) := by
  rcases le_or_gt i (2 * d) with hi | hi
  · obtain ⟨j, hj⟩ : ∃ j, i + j = 2 * d := ⟨2 * d - i, by omega⟩
    obtain ⟨T⟩ := TrFam.nonempty ℓ d
    obtain ⟨⟨B, B'⟩, ⟨hB, hB'⟩, -⟩ := T.exists_pairing hf hj
    refine injective_baseChange _ B B' hB' ((allFin_of_smoothProper hf).nondeg i j (fun n => (mulN _ hj).compr₂ (T.t f n))
      (fun n x hx => T.nondeg₁ hf hj x hx) B hB B' hB') fun z hz y y' => PadicInt.ext_of_toZModPow.1 fun n => ?_
    cases n with
    | zero => exact (ZMod.subsingleton_iff.2 (pow_zero ℓ)).elim _ _
    | succ n =>
      obtain ⟨μ, hμ⟩ := exists_functional hf square T h hj n (y.1 (n + 1)) (y'.1 (n + 1))
      have key : ∀ z : IntegralAdicCohomology ℓ X i ⊗[ℤ_[ℓ]] IntegralAdicCohomology ℓ X i, μ (adicLimitEval Z k (n + 1) (TensorProduct.lift (exteriorProductPadicInt p₁ p₂ h) z)) =
          PadicInt.toZModPow (n + 1)
            (TensorProduct.lift ((LinearMap.mul ℤ_[ℓ] ℤ_[ℓ]).compl₁₂ (B.flip y) (B.flip y')) z) := fun z => by
        induction z with
        | zero => simp only [map_zero]
        | tmul x x' =>
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, adicLimitEval_apply, exteriorProductPadicInt_apply,
            hμ _ _ _ _ (hB (n + 1) x y) (hB (n + 1) x' y'), ← map_mul]
          rfl
        | add a b ha hb => simp only [map_add, ha, hb]
      rw [← key, hz, map_zero, map_zero, map_zero]
  · have : Subsingleton (IntegralAdicCohomology ℓ X i) := ⟨fun x y => Subtype.ext (funext fun n => (TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP hf n i hi).elim _ _)⟩
    exact Function.injective_of_subsingleton _

end KunnethInjective

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
