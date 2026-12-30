import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.GradedCompositionPairing

attribute [local instance] Cycle.fin

section

variable {K A B C : Type} [Field K] [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] [AddCommMonoid C] [Module K C]

theorem app (f : B →ₗ[K] C) (g : A →ₗ[K] B) (x : A) : (f ∘ₗ g) x = f (g x) := (LinearMap.comp_apply f g x).trans rfl

theorem smul_app (c : K) (g : A →ₗ[K] B) (x : A) : (c • g) x = c • g x := (LinearMap.smul_apply c g x).trans rfl

theorem add_app (f g : A →ₗ[K] B) (x : A) : (f + g) x = f x + g x := (LinearMap.add_apply f g x).trans rfl

theorem smul_mul (a b : K) : a • b = a * b := (smul_eq_mul a b).trans rfl

theorem sum_comp_sum {I J : Type} [Fintype I] [Fintype J] (q : I → K) (q' : J → K) (g : I → A →ₗ[K] B) (f : J → B →ₗ[K] C) :
    (∑ j, q' j • f j) ∘ₗ (∑ i, q i • g i) = ∑ m : I × J, (q m.1 * q' m.2) • (f m.2 ∘ₗ g m.1) := by
  refine LinearMap.ext fun x => ?_
  rw [Fintype.sum_prod_type, LinearMap.comp_apply, LinearMap.sum_apply _ _ x, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.smul_sum, smul_smul]

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {T X Y Z Z₁ Z₂ : Scheme.{0}}

theorem pull_pull (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull a i (pull b i x) = pull (a ≫ b) i x :=
  (LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp a b i) x).symm

theorem isPure {f : X ⟶ Sp Qb} (h : IsVariety d f) : IsPure d f := by
  refine ⟨h.2, ⊤, dense_univ, ?_⟩
  have := h.1
  have key : SmoothOfRelativeDimension (0 + d) ((⊤ : X.Opens).ι ≫ f) := inferInstance
  rwa [zero_add] at key

theorem cast_ne : (ℓ : Qb) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem shuffle (S : St_cup ℓ) {k m i j s s' u v n : ℕ} (h₁ : k + m = s) (h₂ : i + j = s') (h₃ : s + s' = n) (h₄ : m + i = u) (h₅ : k + j = v)
    (h₆ : u + v = n) (A : H ℓ T k) (B : H ℓ T m) (x : H ℓ T i) (y : H ℓ T j) :
    adicCupProduct n h₃ (adicCupProduct s h₁ A B) (adicCupProduct s' h₂ x y) = (-1 : ℚ_[ℓ]) ^ (k * u) • adicCupProduct n h₆ (adicCupProduct u h₄ B x) (adicCupProduct v h₅ A y) := by
  rw [← S.assoc (by omega : s + i = k + u) h₂ (by omega : k + u + j = n) h₃, S.assoc h₁ h₄ (by omega : s + i = k + u) rfl,
    S.comm (rfl : k + u = k + u) (add_comm u k), map_smul, LinearMap.smul_apply, S.assoc (add_comm u k) h₅ (by omega : k + u + j = n) h₆]

theorem expand {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) {i : ℕ} (h : i ≤ 2 * d) (v : H ℓ X i) :
    v = ∑ p, t (adicCupProduct _ (Nat.add_sub_cancel' h) v (D.e' i p)) • D.e i p := by
  refine ((D.e i).sum_repr v).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  congr 1
  conv_rhs => rw [← (D.e i).sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, D.dual i h, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem exists_coord (h : Hyper ℓ Qb) (n : ℕ) : ∃ ω : H ℓ (Space Qb n) (2 * n) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective ω ∧
    ω (prod n fun _ => h.h n) = 1 ∧ ∀ x, x = ω x • prod n fun _ => h.h n := by
  have bij : Function.Bijective (LinearMap.toSpanSingleton ℚ_[ℓ] _ (prod n fun _ => h.h n)) :=
    ⟨smul_left_injective ℚ_[ℓ] (h.top n).1, fun x => ((h.top n).2 x).imp fun c e => e.symm⟩
  refine ⟨(LinearEquiv.ofBijective _ bij).symm.toLinearMap, (LinearEquiv.ofBijective _ bij).symm.injective, ?_,
    fun x => ((LinearEquiv.ofBijective _ bij).apply_symm_apply x).symm⟩
  exact (LinearEquiv.ofBijective _ bij).symm_apply_eq.2 (one_smul ℚ_[ℓ] _).symm

theorem exists_cycle (sheets : SheetsOfFiniteMap) {z : Z ⟶ Sp Qb} (hz : IsPure d z) :
    ∃ C : Cycle d z, ∀ (ℓ : ℕ) [Fact ℓ.Prime], C.trace ℓ = trace ℓ d z := by
  obtain ⟨_, pr, -⟩ := (sheets Qb d Z).2 z hz
  have := Fintype.ofFinite (irreducibleComponents Z)
  exact ⟨{ I := irreducibleComponents Z, Z := _, ι := fun C => component C, prime := pr }, fun ℓ _ => (finsum_eq_sum_of_fintype _).symm⟩

theorem trace_eq (sheets : SheetsOfFiniteMap) (prime : St_prime) {z : Z ⟶ Sp Qb} (hz : IsPrime d z) : trace ℓ d z = primeTrace ℓ d z := by
  have := hz.1
  have all (C : irreducibleComponents Z) : C.1 = Set.univ := (irreducibleComponents_eq_singleton (X := Z)).le C.2
  have : Unique (irreducibleComponents Z) :=
    ⟨⟨⟨Set.univ, (irreducibleComponents_eq_singleton (X := Z)).ge rfl⟩⟩, fun C => Subtype.ext (all C)⟩
  refine (finsum_unique _).trans ?_
  generalize (default : irreducibleComponents Z) = C
  have : Surjective (component C) := ⟨Set.range_eq_univ.1 (by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact all C)⟩
  have := isIso_of_isClosedImmersion_of_surjective (component C)
  obtain ⟨x⟩ : Nonempty Z := inferInstance
  exact ((prime Qb ℓ cast_ne d Z).1 z hz).2.2.2 _ _ (((sheets Qb d Z).2 z hz.2).2.1 C) ⟨⊤, ⟨⟨x, trivial⟩⟩, inferInstance⟩

end MainClauses.ArithmeticGeometry.Chow.GradedCompositionPairing
