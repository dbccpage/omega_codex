import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Results.Clauses.Motives.TraceMap.SpecialisationWeights

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties IsLocalRing
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Special

section algebra

theorem chase {Λ A A₁ A₂ B₁ B₂ : Type*} [CommRing Λ] [AddCommGroup A] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [Module Λ A] [Module Λ A₁] [Module Λ A₂] [Module Λ B₁] [Module Λ B₂] {p₁ : A →ₗ[Λ] A₁} {p₂ : A →ₗ[Λ] A₂} {t₁ : B₁ →ₗ[Λ] A₁} {t₂ : B₂ →ₗ[Λ] A₂}
    (inj : Function.Injective p₁) {z x : A} {y₁ : B₁} {y₂ : B₂} {x₂ : A₂} {a b : Λ} (e₁ : p₁ z = t₁ y₁) (e₂ : p₂ z = t₂ y₂)
    (h₁ : t₁ (a • y₁) = p₁ x) (h₂ : t₂ (b • y₂) = x₂) : b • p₂ x = a • x₂ := by
  rw [map_smul, ← e₁, ← map_smul] at h₁
  rw [← inj h₁, ← h₂, map_smul, map_smul, e₂, smul_comm]

variable {F A A₁ A₂ B B₁ B₂ : Type*} [Field F] [AddCommGroup A] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B] [AddCommGroup B₁] [AddCommGroup B₂]
  [Module F A] [Module F A₁] [Module F A₂] [Module F B] [Module F B₁] [Module F B₂] {p₁ : A →ₗ[F] A₁} {p₂ : A →ₗ[F] A₂}

theorem cancel {t₁ : B₁ →ₗ[F] A₁} {t₂ : B₂ →ₗ[F] A₂} {g₁ : B →ₗ[F] B₁} {g₂ : B →ₗ[F] B₂} (inj : Function.Injective p₁) {x x' : A} {y y' : B} {x₂ : A₂} {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hy : c • y = y') (hx : p₁ x = t₁ (g₁ y)) (h₁ : p₁ x' = a • t₁ (g₁ y')) (h₂ : x₂ = b • t₂ (g₂ y'))
    (k : b • p₂ x' = a • x₂) : p₂ x = t₂ (g₂ y) := by
  rw [← hy, map_smul, map_smul] at h₁ h₂
  rw [← hx, ← map_smul, ← map_smul] at h₁
  rw [inj h₁, h₂, map_smul, map_smul, smul_comm] at k
  exact smul_right_injective _ hc (smul_right_injective _ hb (smul_right_injective _ ha k))

theorem exists_compare (Q : Prop) (h : Q → Function.Bijective p₁ ∧ Function.Bijective p₂) :
    ∃ θ : A₁ →ₗ[F] A₂, Q → Function.Bijective θ ∧ ∀ u v, (∀ x, p₁ x = u → p₂ x = v) → θ u = v := by
  by_cases q : Q
  · let e := LinearEquiv.ofBijective p₁ (h q).1
    exact ⟨p₂ ∘ₗ e.symm.toLinearMap, fun _ => ⟨(h q).2.comp e.symm.bijective, fun u v H => H _ (e.apply_symm_apply u)⟩⟩
  · exact ⟨0, fun h => (q h).elim⟩

end algebra

section limit

variable {ℓ : ℕ} [Fact ℓ.Prime] (cup : St_cup ℓ) {X Y : Scheme.{0}} {f : X ⟶ Y} {i : ℕ}
  (h : ∀ n, Function.Bijective (puL (ZMod (ℓ ^ (n + 1))) f i))

include cup h

theorem bijective_int : Function.Bijective (pullInt (ℓ := ℓ) f i) := by
  refine ⟨fun x y e => cup.ext _ _ fun n => (h n).1 (by rw [← cup.level_pull, ← cup.level_pull, e]), fun x => ?_⟩
  have b (n : ℕ) : Function.Bijective (EtaleCohomologyTheory.ConstantSheafCohomology.pull f (EtaleCohomologyTheory.Zn ℓ n) i) := by
    cases n with
    | zero =>
      have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
      have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := Y) i
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ n =>
      refine ⟨fun a a' e => (EtaleCohomologyTheory.levelCohomologyEquiv Y (n + 1) i).injective ((h n).1 ?_), fun a => ?_⟩
      · rw [← EtaleCohomologyTheory.levelCohomologyEquiv_pull, ← EtaleCohomologyTheory.levelCohomologyEquiv_pull, e]
      · obtain ⟨c, hc⟩ := (h n).2 (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i a)
        obtain ⟨c, rfl⟩ := (EtaleCohomologyTheory.levelCohomologyEquiv Y (n + 1) i).surjective c
        exact ⟨c, (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).injective (by rw [EtaleCohomologyTheory.levelCohomologyEquiv_pull, hc])⟩
  choose y hy using fun n => (b n).2 (x.1 n)
  refine ⟨⟨y, fun n m e => (b m).1 ?_⟩, cup.ext _ _ fun n => ?_⟩
  · rw [hy, ← x.2 n m e, ← hy]
    exact EtaleCohomologyTheory.ConstantSheafCohomology.pull_map f _ i _
  · rw [cup.level_pull]
    exact (EtaleCohomologyTheory.levelCohomologyEquiv_pull f (n + 1) i (y (n + 1))).symm.trans (congrArg _ (hy _))

theorem bijective : Function.Bijective (pull (ℓ := ℓ) f i) :=
  ((LinearEquiv.ofBijective _ (bijective_int cup h)).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).bijective

end limit

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : EtaleCohomologyTheory.Trait O K] {d : ℕ}
  {mη : Space K d ⟶ Space O d} (hη : IsChange (algebraMap O K) mη) {ms : Space (ResidueField O) d ⟶ Space O d} (hs : IsChange (residue O) ms)

section

variable {ℓ : ℕ} [Fact ℓ.Prime] (hl : IsUnit (ℓ : O))

include hl

omit hO in
theorem good (n : ℕ) : EtaleCohomologyTheory.Good (ZMod (ℓ ^ (n + 1))) d (Space.π O d) :=
  EtaleCohomologyTheory.good_of_smoothProper hl ⟨DeRhamComparison.smooth_proj O d, d, 𝟙 _, inferInstance, Category.id_comp _⟩ n

include hη in
theorem push (n : ℕ) : (DerivedArrowOver.u mη : DerivedArrowOver mη 0 (done (ZMod (ℓ ^ (n + 1))) _) _).IsPush := EtaleCohomologyTheory.isPush_u_genericFibre hl (good hl n) hη.1

include hη in
theorem bij_η (n : ℕ) (i : ℤ) : Function.Bijective (puL (ZMod (ℓ ^ (n + 1))) mη i) := (push hη hl n).acyc i i (zero_add i)

variable (K) in
include hs in
theorem bij_s (n : ℕ) (i : ℤ) : Function.Bijective (puL (ZMod (ℓ ^ (n + 1))) ms i) :=
  (EtaleCohomologyTheory.acycMap_specialFibre (K := K) hl (good hl n) hs.1).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (EtaleCohomologyTheory.bounded_single₂ _) i i (zero_add i)

end

include hη hs in
theorem key {ℓ : ℕ} [Fact ℓ.Prime] (hl : IsUnit (ℓ : O)) (cup : St_cup ℓ) (generic : All Generic) {ϖ : O} (hϖ : residue O ϖ = 0) (h0 : ϖ ≠ 0)
    {Z Zη Zs : Scheme.{0}} {φ : Z ⟶ Space O d} [IsFinite φ] {φη : Zη ⟶ Space K d} {φs : Zs ⟶ Space (ResidueField O) d} {gη : Zη ⟶ Z} {gs : Zs ⟶ Z}
    (qη : IsPullback gη φη φ mη) (qs : IsPullback gs φs φ ms) (V : (Space O d).Opens) (e : Etale (φ ∣_ V)) (ne : Nonempty (ms ⁻¹ᵁ V)) (neη : Nonempty (mη ⁻¹ᵁ V))
    {y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z (2 * d)} {x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space O d) (2 * d)} {xs : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space (ResidueField O) d) (2 * d)} {a b : ℤ_[ℓ]}
    (ha : Pushes φη (a • pullInt gη (2 * d) y) (pullInt mη (2 * d) x)) (hb : Pushes φs (b • pullInt gs (2 * d) y) xs) :
    b • pullInt ms (2 * d) x = a • xs := cup.ext _ _ fun n => by
  have := hO.cl
  have : IsFinite φη := MorphismProperty.of_isPullback (P := @IsFinite) qη ‹_›
  have lη : (ℓ : K) ≠ 0 := by simpa using (hl.map (algebraMap O K)).ne_zero
  obtain ⟨P, u, -, hu⟩ := DerivedArrowOver.exists_push φη (done (ZMod (ℓ ^ (n + 1))) Zη) 0
  obtain ⟨τ, hτ⟩ := (generic _ ℓ (n + 1) K lη d Zη φη P u hu _ neη (etale_restrict qη V e)).1
  obtain ⟨p⟩ := EtaleCohomologyTheory.Van.nonempty_specializationTraceData (τ := τ) qη qs (push hη hl n) hu
  have h1 := ha n P u hu τ hτ
  have h2 := hb n _ p.φs p.ps p.τs (hasWeight hϖ h0 hη hs V e ne p hτ)
  rw [cup.level_smul a, cup.level_pull gη, cup.level_pull mη] at h1
  rw [cup.level_smul b, cup.level_pull gs] at h2
  rw [cup.level_smul b, cup.level_smul a, cup.level_pull ms]
  exact chase (bij_η hη hl n _).1 (EtaleCohomologyTheory.trL_baseChange p.pO hu p.bη p.wη _ (level y n)) (EtaleCohomologyTheory.trL_baseChange p.pO p.ps p.bs p.ws _ (level y n)) h1 h2

include hη hs in
theorem cycles {ℓ : ℕ} [Fact ℓ.Prime] (hl : IsUnit (ℓ : O)) (cup : St_cup ℓ) (generic : All Generic) (prime : St_prime) {ϖ : O} (hϖ : residue O ϖ = 0) (h0 : ϖ ≠ 0)
    {Z Zη Zs : Scheme.{0}} {φ : Z ⟶ Space O d} [IsFinite φ] {φη : Zη ⟶ Space K d} {φs : Zs ⟶ Space (ResidueField O) d} {gη : Zη ⟶ Z} {gs : Zs ⟶ Z}
    (qη : IsPullback gη φη φ mη) (qs : IsPullback gs φs φ ms) (V : (Space O d).Opens) (e : Etale (φ ∣_ V)) (ne : Nonempty (ms ⁻¹ᵁ V)) (neη : Nonempty (mη ⁻¹ᵁ V))
    {D : Cycle d (φη ≫ Space.π K d)} (hD : D.IsSheets) {C : Cycle d (φs ≫ Space.π _ d)} (hC : C.IsSheets) (y : H ℓ Z (2 * d)) (x : H ℓ (Space O d) (2 * d))
    (hx : pull mη (2 * d) x = D.trace ℓ (pull gη (2 * d) y)) : pull ms (2 * d) x = C.trace ℓ (pull gs (2 * d) y) := by
  have := hO.cl
  have := hO.cl'
  have : IsFinite φη := MorphismProperty.of_isPullback (P := @IsFinite) qη ‹_›
  have : IsFinite φs := MorphismProperty.of_isPullback (P := @IsFinite) qs ‹_›
  have lη : (ℓ : K) ≠ 0 := by simpa using (hl.map (algebraMap O K)).ne_zero
  have ls : (ℓ : ResidueField O) ≠ 0 := by simpa using (hl.map (residue O)).ne_zero
  obtain ⟨m, y', hy⟩ := cup.rat_surj y
  obtain ⟨a, xη, a0, a1, a2⟩ := (prime K ℓ lη d Zη).2 φη D hD (pullInt gη (2 * d) y')
  obtain ⟨b, xs, b0, b1, b2⟩ := (prime _ ℓ ls d Zs).2 φs C hC (pullInt gs (2 * d) y')
  obtain ⟨x', rfl⟩ := (bijective_int (i := 2 * d) cup fun n => bij_η hη hl n _).2 xη
  have k := congrArg rat (key hη hs hl cup generic hϖ h0 qη qs V e ne neη a1 b1)
  rw [cup.rat_smul b, cup.rat_smul a, ← cup.rat_pull ms] at k
  rw [← cup.rat_pull mη, ← cup.rat_pull gη] at a2
  rw [← cup.rat_pull gs] at b2
  exact cancel (bijective (i := 2 * d) cup fun n => bij_η hη hl n _).1 (PadicInt.coe_ne_zero.2 a0) (PadicInt.coe_ne_zero.2 b0)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) hy hx a2 b2 k

end Special

end MainClauses.ArithmeticGeometry.Chow
