import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Compose

attribute [local instance] Cycle.fin
attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct

section linear

variable {K A B C N P : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] {I : Type} [Fintype I]

theorem app (f : B →ₗ[K] C) (g : A →ₗ[K] B) (x : A) : (f ∘ₗ g) x = f (g x) := rfl

theorem val (ω : B →ₗ[K] K) {g : A →ₗ[K] B} {x : A} {v : B} {c : K} (h : ω v = 1) (e : g x = c • v) : (ω ∘ₗ g) x = c := by
  simp [e, h]

theorem pair_sum (τ : N →ₗ[K] P) (c : A →ₗ[K] B →ₗ[K] N) (q : I → K) (G : I → Module.End K A) (x : A) (y : B) :
    τ (c ((∑ s, q s • G s) x) y) = ∑ s, q s • τ (c (G s x) y) := by
  simp

theorem diag_sum {J : I → Type} [∀ k, Fintype (J k)] (τ : N →ₗ[K] K) (c : A →ₗ[K] B →ₗ[K] N) (ε : I → K) (F : ∀ k, J k → A) (w : B) :
    τ (c (∑ k, ε k • ∑ p, F k p) w) = ∑ k, ∑ p, ε k * τ (c (F k p) w) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem basis_sum (τ : N →ₗ[K] K) (c : A →ₗ[K] B →ₗ[K] N) (g : C →ₗ[K] A) (y : B) (r : K) {κ : I → K} {e : I → C} {v : C} (h : v = ∑ p, κ p • e p) :
    ∑ p, r * (κ p * τ (c (g (e p)) y)) = r * τ (c (g v) y) := by
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem solve [CharZero K] {J : Bool → Type} [∀ k, Fintype (J k)] {τ : N →ₗ[K] K} {c : A →ₗ[K] B →ₗ[K] N} {ω : P →ₗ[K] K} (inj : Function.Injective ω)
    {g : C →ₗ[K] P} {z : C} {a a' : A} {w : B} {r s s' : ℚ} (hr : r ≠ 0) (q : ∀ k, J k → ℚ) (S : ∀ k, J k → P)
    (key : τ (c ((s : K) • a + (s' : K) • a') w) = r * (ω ∘ₗ g) z) (e₁ : τ (c a w) = ∑ m, q true m * ω (S true m))
    (e₂ : τ (c a' w) = ∑ m, q false m * ω (S false m)) : g z = ∑ k, ∑ m, ((r⁻¹ * (bif k then s else s') * q k m : ℚ) : K) • S k m := by
  have hr' : (r : K) ≠ 0 := Rat.cast_ne_zero.2 hr
  refine inj (mul_left_cancel₀ hr' (key.symm.trans ?_))
  simp only [e₁, e₂, LinearMap.add_apply, LinearMap.smul_apply, Fintype.sum_bool, map_add, map_sum, map_smul, smul_eq_mul, Bool.cond_true, Bool.cond_false,
    Rat.cast_mul, Rat.cast_inv, mul_add, Finset.mul_sum, mul_assoc, mul_inv_cancel_left₀ hr']

end linear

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

theorem sign {i n : ℕ} (h : i ≤ n) : (-1 : ℚ_[ℓ]) ^ i * (-1) ^ (i * n) * (-1) ^ ((n - i) * i) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← pow_add, ← pow_add, Nat.add_sub_cancel_left, (by ring : i + i * (i + m) + m * i = i * (i + 1) + 2 * (m * i))]
  exact ((Nat.even_mul_succ_self i).add (even_two_mul _)).neg_one_pow

set_option maxHeartbeats 400000 in
theorem diag_cup (S : St_cup ℓ) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (b : Z₁ ⟶ X) (a : Z₂ ⟶ X) (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂)
    (t₁ : H ℓ Z₁ (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (t₂ : H ℓ Z₂ (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (τ : H ℓ T (2 * (d + d)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (r : ℚ_[ℓ])
    (hn : 2 * d + 2 * d = 2 * (d + d)) (v₁ : ∀ i, 2 * d < i → Subsingleton (H ℓ Z₁ i)) (v₂ : ∀ i, 2 * d < i → Subsingleton (H ℓ Z₂ i))
    (hτ : ∀ x x', τ (adicCupProduct _ hn (pull p₁ _ x) (pull p₂ _ x')) = r * t₁ x * t₂ x') {i : ℕ} (h : i ≤ 2 * d) (x : H ℓ Z₁ i) (y : H ℓ Z₂ (2 * d - i))
    (v : H ℓ X i) (hv : ∀ y', t (adicCupProduct _ (Nat.add_sub_cancel' h) v y') = t₁ (adicCupProduct _ (Nat.add_sub_cancel' h) x (pull b _ y'))) :
    τ (adicCupProduct _ hn (D.diag (p₂ ≫ a) (p₁ ≫ b)) (adicCupProduct _ (Nat.add_sub_cancel' h) (pull p₁ i x) (pull p₂ _ y))) =
      r * t₂ (adicCupProduct _ (Nat.add_sub_cancel' h) (pull a i v) y) := by
  have key (α : H ℓ Z₂ i) (β : H ℓ Z₁ (2 * d - i)) : (-1 : ℚ_[ℓ]) ^ i * τ (adicCupProduct _ hn (adicCupProduct _ (Nat.add_sub_cancel' h) (pull p₂ _ α) (pull p₁ _ β))
      (adicCupProduct _ (Nat.add_sub_cancel' h) (pull p₁ i x) (pull p₂ _ y))) =
        r * (t₁ (adicCupProduct _ (Nat.add_sub_cancel' h) x β) * t₂ (adicCupProduct _ (Nat.add_sub_cancel' h) α y)) := by
    rw [shuffle S _ _ _ (Nat.sub_add_cancel h) (Nat.add_sub_cancel' h) hn, ← S.pull_cup, ← S.pull_cup, map_smul, hτ,
      S.comm (Nat.sub_add_cancel h) (Nat.add_sub_cancel' h) β x, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (r * (t₁ (adicCupProduct _ (Nat.add_sub_cancel' h) x β) * t₂ (adicCupProduct _ (Nat.add_sub_cancel' h) α y))) * sign (ℓ := ℓ) h
  have zero (k : ℕ) (hk : k ≤ 2 * d) (ne : k ≠ i) (α : H ℓ Z₂ k) (β : H ℓ Z₁ (2 * d - k)) :
      adicCupProduct _ hn (adicCupProduct _ (Nat.add_sub_cancel' hk) (pull p₂ _ α) (pull p₁ _ β)) (adicCupProduct _ (Nat.add_sub_cancel' h) (pull p₁ i x) (pull p₂ _ y)) = 0 := by
    rw [shuffle S _ _ _ rfl rfl (by omega), ← S.pull_cup, ← S.pull_cup]
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [(v₁ _ (by omega)).elim (adicCupProduct _ rfl β x) 0, map_zero, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [(v₂ _ (by omega)).elim (adicCupProduct _ rfl α y) 0, map_zero, map_zero, smul_zero]
  have move (k : ℕ) (hk : k ≤ 2 * d) (α : H ℓ X k) (β : H ℓ X (2 * d - k)) : adicCupProduct _ (Nat.add_sub_cancel' hk) (pull (p₂ ≫ a) _ α) (pull (p₁ ≫ b) _ β) =
      adicCupProduct _ (Nat.add_sub_cancel' hk) (pull p₂ _ (pull a _ α)) (pull p₁ _ (pull b _ β)) :=
    congrArg₂ (fun A B => adicCupProduct _ (Nat.add_sub_cancel' hk) A B) (pull_pull p₂ a _ α).symm (pull_pull p₁ b _ β).symm
  rw [Dual.diag]
  refine (diag_sum (J := fun k : Fin (2 * d + 1) => Fin (D.r k)) τ (adicCupProduct _ hn) _ _ _).trans ?_
  refine (Fintype.sum_eq_single (⟨i, Nat.lt_succ_of_le h⟩ : Fin (2 * d + 1)) fun k ne => Finset.sum_eq_zero fun p _ => ?_).trans ?_
  · refine mul_eq_zero_of_right _ ((congrArg τ ?_).trans (map_zero τ))
    exact (congrArg (fun A => adicCupProduct _ hn A _) (move k (Nat.le_of_lt_succ k.2) _ _)).trans (zero k (Nat.le_of_lt_succ k.2) (fun e => ne (Fin.ext e)) _ _)
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (basis_sum t₂ (adicCupProduct _ (Nat.add_sub_cancel' h)) (pull a i) y r (expand D h v))
    exact (congrArg (fun A => (-1 : ℚ_[ℓ]) ^ i * τ (adicCupProduct _ hn A _)) (move i h (D.e i p) (D.e' i p))).trans
      ((key _ _).trans (congrArg (fun c => r * (c * _)) (hv (D.e' i p)).symm))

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

variable {f : X ⟶ Sp Qb}

theorem gysin_spec (duality : St_duality) (hf : IsVariety d f) (b : Z ⟶ X) {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ Z i) (y : H ℓ X j) :
    trace ℓ d f (adicCupProduct _ h (gysin ℓ d f b i x) y) = trace ℓ d (b ≫ f) (adicCupProduct _ h x (pull b j y)) :=
  Classical.epsilon_spec ((duality ℓ d X f hf).2.2.1 Z b i).exists j h x y

attribute [local irreducible] gysin trace primeTrace

theorem act (sheets : SheetsOfFiniteMap) (prime : St_prime) (duality : St_duality) (hf : IsVariety d f) (a b : Z ⟶ X) (hb : IsPrime d (b ≫ f)) {i j : ℕ}
    (h : i + j = 2 * d) (x : H ℓ X i) (y : H ℓ X j) :
    trace ℓ d f (adicCupProduct _ h ((gysin ℓ d f b i ∘ₗ pull a i) x) y) = primeTrace ℓ d (b ≫ f) (adicCupProduct _ h (pull a i x) (pull b j y)) :=
  (congrArg (fun z => trace ℓ d f (adicCupProduct _ h z y)) (app (gysin ℓ d f b i) (pull a i) x)).trans
    ((gysin_spec duality hf b h _ y).trans (LinearMap.congr_fun (trace_eq sheets prime hb) _))

theorem ext (duality : St_duality) (hf : IsVariety d f) {i : ℕ} (u u' : Module.End ℚ_[ℓ] (H ℓ X i)) (e : ∀ (h : i ≤ 2 * d) x y,
    trace ℓ d f (adicCupProduct _ (Nat.add_sub_cancel' h) (u x) y) = trace ℓ d f (adicCupProduct _ (Nat.add_sub_cancel' h) (u' x) y)) : u = u' := by
  by_cases h : i ≤ 2 * d
  · refine LinearMap.ext fun x => sub_eq_zero.1 ((duality ℓ d X f hf).2.1 _ _ (Nat.add_sub_cancel' h) _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, map_sub, e h, sub_self]
  · exact ((duality ℓ d X f hf).2.2.1 X (𝟙 X) i).unique (fun j e => absurd e (by omega)) fun j e => absurd e (by omega)

theorem of_cycles (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (duality : St_duality) (hf : IsVariety d f) (a b : T ⟶ X) {t : T ⟶ Sp Qb}
    (ha : a ≫ f = t) (hb : b ≫ f = t) {J : Type} [Fintype J] (C : J → Cycle d t) (q : ∀ j, (C j).I → ℚ)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i))
    (hu : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (h : i ≤ 2 * d) x y, trace ℓ d f (adicCupProduct _ (Nat.add_sub_cancel' h) (u ℓ i x) y) =
      ∑ j, ∑ m, (q j m : ℚ_[ℓ]) • primeTrace ℓ d ((C j).ι m ≫ t) (pull ((C j).ι m) _ (adicCupProduct _ (Nat.add_sub_cancel' h) (pull a i x) (pull b _ y)))) :
    IsAlgebraic d f @u := by
  have pr (j : J) (m : (C j).I) : IsPrime d (((C j).ι m ≫ b) ≫ f) := by
    rw [Category.assoc, hb]
    exact (C j).prime m
  have main (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : u ℓ i = ∑ s : Σ j, (C j).I,
      (q s.1 s.2 : ℚ_[ℓ]) • (gysin ℓ d f ((C s.1).ι s.2 ≫ b) i ∘ₗ pull ((C s.1).ι s.2 ≫ a) i) := by
    refine ext duality hf _ _ fun h x y => (hu ℓ i h x y).trans ((Fintype.sum_sigma' _).symm.trans ?_)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => congrArg _ ?_) (pair_sum (trace ℓ d f) (adicCupProduct _ (Nat.add_sub_cancel' h)) _ _ x y).symm
    refine Eq.trans ?_ (act sheets prime duality hf _ _ (pr s.1 s.2) _ x y).symm
    rw [Category.assoc, hb]
    exact congrArg _ (((ring ℓ).pull_cup _ _ _ _).trans
      (congrArg₂ (fun A B => adicCupProduct _ (Nat.add_sub_cancel' h) A B) (pull_pull _ a i x) (pull_pull _ b _ y)))
  exact ⟨{ I := Σ j, (C j).I, Z := fun s => (C s.1).Z s.2, ι := fun s => (C s.1).ι s.2 ≫ b, prime := fun s => pr s.1 s.2 },
    fun s => (C s.1).ι s.2 ≫ a, fun s => q s.1 s.2, fun s => by simp only [Category.assoc, ha, hb], main⟩

theorem of_sum {J : Type} [Fintype J] (q : J → ℚ) (v : J → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i))
    (hv : ∀ j, IsAlgebraic d f (@v j)) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i))
    (hu : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), u ℓ i = ∑ j, (q j : ℚ_[ℓ]) • v j ℓ i) : IsAlgebraic d f @u := by
  choose C a r ha hC using hv
  refine ⟨{ I := Σ j, (C j).I, Z := fun s => (C s.1).Z s.2, ι := fun s => (C s.1).ι s.2, prime := fun s => (C s.1).prime s.2 },
    fun s => a s.1 s.2, fun s => q s.1 * r s.1 s.2, fun s => ha s.1 s.2, fun ℓ _ i => ?_⟩
  refine Eq.trans ?_ (Fintype.sum_sigma _).symm
  rw [hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_smul, Rat.cast_mul]

theorem two (ring : Cup) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) (duality : St_duality) (split : St_split)
    (product : St_product) (cap : St_cap) (hf : IsVariety d f) (a₁ b₁ : Z₁ ⟶ X) (a₂ b₂ : Z₂ ⟶ X) (h₁ : a₁ ≫ f = b₁ ≫ f) (h₂ : a₂ ≫ f = b₂ ≫ f)
    (q₁ : IsPrime d (b₁ ≫ f)) (q₂ : IsPrime d (b₂ ≫ f)) :
    IsAlgebraic d f fun ℓ _ i => (gysin ℓ d f b₂ i ∘ₗ pull a₂ i) * (gysin ℓ d f b₁ i ∘ₗ pull a₁ i) := by
  obtain ⟨pP, r, hr, hP⟩ := product Qb d d Z₁ Z₂ _ _ q₁ q₂
  obtain ⟨-, _, -, hP'⟩ := product Qb d d Z₂ Z₁ _ _ q₂ q₁
  have w := pullback.condition (f := b₁ ≫ f) (g := b₂ ≫ f)
  generalize pullback.fst (b₁ ≫ f) (b₂ ≫ f) = p₁ at pP hP w
  generalize pullback.snd (b₁ ≫ f) (b₂ ≫ f) = p₂ at hP w
  rw [← Category.assoc p₁ b₁ f] at pP hP
  obtain ⟨C₀, hC₀⟩ := exists_cycle sheets (isPure hf)
  obtain ⟨T, ρ, A, A', s, s', pT, bir, hT⟩ := split Qb d (d + d) X _ f hf (p₂ ≫ a₂) (p₁ ≫ b₁) (by simp only [Category.assoc, h₂, w]) pP C₀
  choose C q hC using fun k : Bool => cap Qb d d T _ pT (bif k then A else A')
  refine of_cycles ring sheets prime duality hf ((ρ ≫ p₁) ≫ a₁) ((ρ ≫ p₂) ≫ b₂) (by simp only [Category.assoc, h₁]) (by simp only [Category.assoc, w]) C
    (fun k m => r⁻¹ * (bif k then s else s') * q k m) _ fun ℓ _ i hi x y => ?_
  obtain ⟨h⟩ := hyper Qb ℓ cast_ne
  obtain ⟨ω, inj, ω₁, hω⟩ := exists_coord h d
  obtain ⟨ω', -, ω₁', -⟩ := exists_coord h (d + d)
  obtain ⟨D⟩ : Nonempty (Dual d (ω ∘ₗ C₀.trace ℓ)) := by
    rw [hC₀]
    exact ((duality ℓ d X f hf).2.2.2 ω inj).nonempty
  have hn : 2 * d + 2 * d = 2 * (d + d) := by omega
  have inv (z) := (app _ _ z).symm.trans (LinearMap.congr_fun (((prime Qb ℓ cast_ne (d + d) _).1 _ pP).2.2.2 T ρ pT bir) z)
  have hc {B : Scheme.{0}} (g : H ℓ B (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space Qb d) (2 * d)) (z) : g z = (ω ∘ₗ g) z • prod d fun _ => h.h d :=
    (hω _).trans (congrArg (fun c : ℚ_[ℓ] => c • prod d fun _ => h.h d) (app ω g z).symm)
  have up (z : H ℓ Z₁ (2 * d)) (z' : H ℓ Z₂ (2 * d)) : adicCupProduct _ hn (pull (ρ ≫ p₁) _ z) (pull (ρ ≫ p₂) _ z') = pull ρ _ (adicCupProduct _ hn (pull p₁ _ z) (pull p₂ _ z')) :=
    (((ring ℓ).pull_cup ρ hn _ _).trans (congrArg₂ (fun A B => adicCupProduct _ hn A B) (pull_pull ρ p₁ _ z) (pull_pull ρ p₂ _ z'))).symm
  have key := diag_cup (ring ℓ) D b₁ a₂ (ρ ≫ p₁) (ρ ≫ p₂) (ω ∘ₗ primeTrace ℓ d (b₁ ≫ f)) (ω ∘ₗ primeTrace ℓ d (b₂ ≫ f))
    (ω' ∘ₗ primeTrace ℓ (d + d) (ρ ≫ (p₁ ≫ b₁) ≫ f)) r hn (hP ℓ cast_ne).1 (hP' ℓ cast_ne).1
    (fun z z' => val ω' ω₁' ((congrArg _ (up z z')).trans ((inv _).trans ((hP ℓ cast_ne).2 h z z' _ _ (hc _ z) (hc _ z')))))
    hi (pull a₁ i x) (pull b₂ _ y) ((gysin ℓ d f b₁ i ∘ₗ pull a₁ i) x) fun y' => (app ω (C₀.trace ℓ) _).trans ((congrArg ω
      ((LinearMap.congr_fun (hC₀ ℓ) _).trans (act sheets prime duality hf a₁ b₁ q₁ _ x y'))).trans (app ω (primeTrace ℓ d (b₁ ≫ f)) _).symm)
  have eD := (congrArg₂ D.diag (Category.assoc ρ p₂ a₂) (Category.assoc ρ p₁ b₁)).trans (hT ℓ cast_ne h ω D ω₁)
  have eW := congrArg₂ (fun A B => adicCupProduct _ (Nat.add_sub_cancel' hi) A B) (pull_pull (ρ ≫ p₁) a₁ i x) (pull_pull (ρ ≫ p₂) b₂ _ y)
  have key' := (congrArg₂ (fun A B => (ω' ∘ₗ primeTrace ℓ (d + d) (ρ ≫ (p₁ ≫ b₁) ≫ f)) (adicCupProduct _ hn A B)) eD eW).symm.trans key
  beta_reduce at key'
  refine (congrArg (fun z => trace ℓ d f (adicCupProduct _ (Nat.add_sub_cancel' hi) z y))
    (Module.End.mul_apply (gysin ℓ d f b₂ i ∘ₗ pull a₂ i) (gysin ℓ d f b₁ i ∘ₗ pull a₁ i) x)).trans ((act sheets prime duality hf a₂ b₂ q₂ _ _ y).trans ?_)
  exact solve (J := fun k => (C k).I) inj hr q _ key' (val ω' ω₁' (hC true ℓ cast_ne h _ _ fun m => hω _))
    (val ω' ω₁' (hC false ℓ cast_ne h _ _ fun m => hω _))

end Compose

open Compose in
theorem st_compose (cup : Cup) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) (_natural : St_natural) (duality : St_duality)
    (split : St_split) (product : St_product) (cap : St_cap) : St_compose := by
  intro d X f hf
  refine ⟨fun Z a b h pure => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_cycle sheets pure
    refine of_cycles cup sheets prime duality hf a b h rfl (fun _ : Unit => C) (fun _ _ => 1) _ fun ℓ _ i hi x y => ?_
    rw [LinearMap.comp_apply, gysin_spec duality hf, ← hC, Fintype.sum_unique, Cycle.trace, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [Rat.cast_one, one_smul, LinearMap.comp_apply]
  · rintro u u' ⟨C, a, q, ha, hu⟩ ⟨C', a', q', ha', hu'⟩
    let _ := C.fin
    let _ := C'.fin
    refine of_sum (fun s : C.I × C'.I => q s.1 * q' s.2) _
      (fun s => two cup sheets hyper prime duality split product cap hf (a' s.2) _ (a s.1) _ (ha' _) (ha _) (C'.prime _) (C.prime _)) _ fun ℓ _ i => ?_
    rw [hu, hu', Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by rw [smul_mul_smul_comm, Rat.cast_mul]

end MainClauses.ArithmeticGeometry.Chow
