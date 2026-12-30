import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FiniteSchemes
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace CupLeaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

theorem ext (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (h : ∀ n, level x n = level y n) : x = y :=
  Subtype.ext (funext fun n => (x.2 _ _ n.le_succ).symm.trans
    ((congrArg _ ((EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).injective (h n))).trans (y.2 _ _ n.le_succ)))

theorem level_add (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (n : ℕ) : level (x + y) n = level x n + level y n := map_add (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i) _ _

theorem level_zero (n : ℕ) : level (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) n = 0 := map_zero (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i)

theorem level_smul (c : ℤ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (n : ℕ) :
    level (c • x) n = (PadicInt.toZModPow (n + 1) c : ZMod (ℓ ^ (n + 1))) • level x n := EtaleCohomologyTheory.levelCohomologyEquiv_smul _ _ c _

theorem level_pull (f : X ⟶ Y) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) (n : ℕ) : level (pullInt f i x) n = puL _ f i (level x n) :=
  (congrArg (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i) (EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply f i (n + 1) x)).trans (EtaleCohomologyTheory.levelCohomologyEquiv_pull f _ i _)

theorem level_cup (h : i + j = k) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) (n : ℕ) :
    level (cupInt k h x y) n = (level y n).comp (level x n) (𝟙 X) k := EtaleCohomologyTheory.levelCohomologyEquiv_mul h _ _

theorem unit_val (n : ℕ) (p : X) :
    EtaleCohomologyTheory.he0 X (EtaleCohomologyTheory.Zn ℓ n) (EtaleCohomologyTheory.cmp X n 0 (Abelian.Ext.mk₀ (𝟙 _))) p = (1 : ZMod (ℓ ^ n)) :=
  ((EtaleCohomologyTheory.zmodPowRestrictScalars ℓ n).he0_chg _ p).trans (EtaleCohomologyTheory.he0_one p)

variable (ℓ X) in
def unit : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X 0 := ⟨fun n => EtaleCohomologyTheory.cmp X n 0 (Abelian.Ext.mk₀ (𝟙 _)), fun n m e =>
  (EtaleCohomologyTheory.he0 X (EtaleCohomologyTheory.Zn ℓ m)).injective (LocallyConstant.ext fun p => (EtaleCohomologyTheory.he0_map (EtaleCohomologyTheory.Zn.r e) _ p).trans
    ((congrArg _ (unit_val n p)).trans ((map_one (ZMod.castHom (pow_dvd_pow ℓ e) (ZMod (ℓ ^ m)))).trans (unit_val m p).symm)))⟩

theorem level_unit (n : ℕ) : level (unit ℓ X) n = DerivedArrowOver.id _ :=
  (congrArg (EtaleCohomologyTheory.extCohomologyEquiv X _ 0) ((EtaleCohomologyTheory.cmp X (n + 1) 0).symm_apply_apply _)).trans
    ((EtaleCohomologyTheory.extEquiv_mk₀ _).trans (congrArg DerivedArrowOver.ofD₀ ((EtaleCohomologyTheory.singleTerm₂ _ X).map_id _)))

theorem level_one (n : ℕ) : level (oneInt ℓ X) n = DerivedArrowOver.id _ :=
  Classical.epsilon_spec (p := fun x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X 0 => ∀ n, level x n = DerivedArrowOver.id _) ⟨_, level_unit⟩ n

theorem puL_zero_id {Λ : Type} [CommRing Λ] (f : X ⟶ Y) : puL Λ f 0 (DerivedArrowOver.id _) = DerivedArrowOver.id _ :=
  DerivedArrowOver.wt_act_eq_of (DerivedArrowOver.u f) _ (zero_add 0) _ (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id])

theorem pullInt_cup (f : X ⟶ Y) (h : i + j = k) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y j) :
    pullInt f k (cupInt k h x y) = cupInt k h (pullInt f i x) (pullInt f j y) := ext _ _ fun n => by
  rw [level_pull, level_cup, level_cup, level_pull, level_pull, EtaleCohomologyTheory.puL_mul' f (by omega)]

theorem pullInt_one (f : X ⟶ Y) : pullInt f 0 (oneInt ℓ Y) = oneInt ℓ X := ext _ _ fun n => by
  rw [level_pull, level_one, level_one]; exact puL_zero_id f

theorem one_cupInt (h) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : cupInt i h (oneInt ℓ X) x = x := ext _ _ fun n => by
  rw [level_cup, level_one]; exact DerivedArrowOver.comp_id _

theorem cupInt_comm (h : i + j = k) (h') (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) :
    cupInt k h x y = (-1 : ℤ_[ℓ]) ^ (i * j) • cupInt k h' y x := Subtype.ext (funext fun _ => EtaleCohomologyTheory.mulN_comm h _ _)

theorem cupInt_assoc {a b c : ℕ} (ha : i + j = a) (hb : j + k = b) (hc : a + k = c) (hc') (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) (z : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X k) :
    cupInt c hc (cupInt a ha x y) z = cupInt c hc' x (cupInt b hb y z) := ext _ _ fun n => by
  rw [level_cup, level_cup, level_cup, level_cup]
  exact (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega)).symm

theorem rat_add (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat (x + y) = rat x + rat y := tmul_add _ _ _

theorem rat_zero : rat (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) = 0 := tmul_zero _ _

theorem one_tmul_smul {M : Type} [AddCommMonoid M] [Module ℤ_[ℓ] M] (c : ℤ_[ℓ]) (x : M) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (c • x) = (c : ℚ_[ℓ]) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) := by
  rw [tmul_smul]; exact (algebraMap_smul ℚ_[ℓ] c _).symm

theorem rat_smul (c : ℤ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat (c • x) = (c : ℚ_[ℓ]) • rat x := one_tmul_smul c x

theorem rat_pull (f : X ⟶ Y) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) : pull f i (rat x) = rat (pullInt f i x) := EtaleCohomologyTheory.W_tmul_pull f i 1 x

theorem bilinear_tmul {M N P : Type} [AddCommMonoid M] [Module ℤ_[ℓ] M] [AddCommMonoid N] [Module ℤ_[ℓ] N] [AddCommMonoid P] [Module ℤ_[ℓ] P]
    (B : M →ₗ[ℤ_[ℓ]] N →ₗ[ℤ_[ℓ]] P) (x : M) (y : N) :
    TensorProduct.curry ((TensorProduct.lift B).baseChange ℚ_[ℓ] ∘ₗ (AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ] M N).symm.toLinearMap)
      (1 ⊗ₜ x) (1 ⊗ₜ y) = 1 ⊗ₜ B x y := by simp

theorem bilinear_tmul' {M N P : Type} [AddCommMonoid M] [Module ℤ_[ℓ] M] [AddCommMonoid N] [Module ℤ_[ℓ] N] [AddCommMonoid P] [Module ℤ_[ℓ] P]
    (B : M →ₗ[ℤ_[ℓ]] N →ₗ[ℤ_[ℓ]] P) (F : EtaleCohomologyTheory.padicBaseChangeObj ℓ M →ₗ[ℚ_[ℓ]] EtaleCohomologyTheory.padicBaseChangeObj ℓ N →ₗ[ℚ_[ℓ]] EtaleCohomologyTheory.padicBaseChangeObj ℓ P)
    (hF : F = TensorProduct.curry ((TensorProduct.lift B).baseChange ℚ_[ℓ] ∘ₗ (AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ] M N).symm.toLinearMap))
    (x : M) (y : N) : F (1 ⊗ₜ x) (1 ⊗ₜ y) = 1 ⊗ₜ B x y := by subst hF; exact bilinear_tmul B x y

theorem rat_cup (h : i + j = k) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) : adicCupProduct k h (rat x) (rat y) = rat (cupInt k h x y) :=
  bilinear_tmul' (cupInt k h) (adicCupProduct k h) rfl x y

theorem rat_surj (v : H ℓ X i) : ∃ (m : ℕ) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i), (ℓ : ℚ_[ℓ]) ^ m • v = rat x := EtaleCohomologyTheory.exists_pow_smul_eq_one_tmul (M := EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) v

theorem rat_tors (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (h : rat x = 0) : ∃ m : ℕ, (ℓ : ℤ_[ℓ]) ^ m • x = 0 := EtaleCohomologyTheory.torsion_exists_pow_smul_eq_zero_of_one_tmul_eq_zero (M := EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) x h

theorem rat_eq (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (h : rat x = rat y) : ∃ m : ℕ, (ℓ : ℤ_[ℓ]) ^ m • x = (ℓ : ℤ_[ℓ]) ^ m • y := by
  have e := rat_add (x - y) y
  rw [sub_add_cancel, h] at e
  obtain ⟨m, hm⟩ := rat_tors (x - y) (by simpa using e)
  exact ⟨m, by rwa [smul_sub, sub_eq_zero] at hm⟩

theorem exists_rat (v : H ℓ X i) : ∃ (c : ℚ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i), c ≠ 0 ∧ v = c • rat x := by
  obtain ⟨m, x, h⟩ := rat_surj v
  have h0 : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  exact ⟨_, x, inv_ne_zero h0, by rw [← h, inv_smul_smul₀ h0]⟩

theorem subsingleton_of_levels (h : ∀ n, Subsingleton (EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) i)) : Subsingleton (H ℓ X i) :=
  subsingleton_of_forall_eq 0 fun v => by
    obtain ⟨c, x, -, rfl⟩ := exists_rat v
    rw [ext x 0 fun n => (h n).elim _ _, rat_zero, smul_zero]

theorem point_span {κ : Type} [Field κ] (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Sp κ) 0) : ∃ c : ℤ_[ℓ], x = c • oneInt ℓ (Sp κ) := by
  obtain ⟨c, hc⟩ := EtaleCohomologyTheory.exists_padicInt_of_compatible_zmod (l := ℓ) (fun n => EtaleCohomologyTheory.he0 _ (EtaleCohomologyTheory.Zn ℓ n) (x.1 n) (IsLocalRing.closedPoint κ)) fun n m e =>
    (EtaleCohomologyTheory.he0_map (EtaleCohomologyTheory.Zn.r e) (x.1 n) _).symm.trans (congrArg (fun t => EtaleCohomologyTheory.he0 _ (EtaleCohomologyTheory.Zn ℓ m) t (IsLocalRing.closedPoint κ)) (x.2 n m e))
  refine ⟨c, ?_⟩
  rw [ext (oneInt ℓ (Sp κ)) (unit ℓ _) fun n => (level_one n).trans (level_unit n).symm]
  refine Subtype.ext (funext fun n => (EtaleCohomologyTheory.he0 _ (EtaleCohomologyTheory.Zn ℓ n)).injective (LocallyConstant.ext fun p => ?_))
  obtain rfl := EtaleCohomologyTheory.spec_field_eq_closedPoint p
  refine (hc n).symm.trans (Eq.symm ?_)
  refine (congrArg (fun t : LocallyConstant (Sp κ) (EtaleCohomologyTheory.Zn ℓ n) => t (IsLocalRing.closedPoint κ)) (map_smul (EtaleCohomologyTheory.he0 _ (EtaleCohomologyTheory.Zn ℓ n)) c ((unit ℓ (Sp κ)).1 n))).trans ?_
  exact (congrArg (fun t : EtaleCohomologyTheory.Zn ℓ n => c • t) (unit_val n _)).trans (mul_one (PadicInt.toZModPow n c))

theorem point_one {κ : Type} [Field κ] [IsAlgClosed κ] : one ℓ (Sp κ) ≠ 0 := fun h => by
  obtain ⟨m, hm⟩ := rat_tors _ h
  have e := level_smul ((ℓ : ℤ_[ℓ]) ^ m) (oneInt ℓ (Sp κ)) m
  rw [hm, level_zero, level_one] at e
  have e' : (PadicInt.toZModPow (m + 1) ((ℓ : ℤ_[ℓ]) ^ m) : ZMod (ℓ ^ (m + 1))) = 0 :=
    (EtaleCohomologyTheory.wt_hhΩ_zero (Ω := κ)).1 (e.symm.trans (zero_smul _ _).symm)
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : ℓ.Prime).one_lt] at e'
  omega

end CupLeaf

end MainClauses.ArithmeticGeometry.Chow
