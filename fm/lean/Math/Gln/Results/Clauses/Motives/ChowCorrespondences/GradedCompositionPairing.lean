import Gln.Results.Clauses.Motives.HomologicalMotives.Steps
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedCompositionLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)
open DirectSum (lof)

namespace MainClauses.ArithmeticGeometry.Chow

namespace GradedCompositionPairing

attribute [local instance] Cycle.fin
attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {d d' e e₁ e₂ : ℕ} {T X Y W Z Z₁ Z₂ : Scheme.{0}}

theorem sign {k m i : ℕ} (h : k + m = 2 * d) (h' : m + i = 2 * e) : (-1 : ℚ_[ℓ]) ^ k * (-1) ^ (k * (2 * e)) * (-1) ^ (m * i) = 1 := by
  rw [← pow_add, ← pow_add]
  refine Even.neg_one_pow ?_
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b := ⟨k / 2, by omega⟩
    exact ⟨b + b * (2 * e) + a * i, by ring⟩
  · obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, i = 2 * c + 1 := ⟨i / 2, by omega⟩
    exact ⟨b + (2 * b + 1) * e + 2 * a * c + a + c + 1, by ring⟩

section diag

variable (S : St_cup ℓ) {t : H ℓ Y (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (b : Z₁ ⟶ Y) (a : Z₂ ⟶ Y) (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂) {n i j s : ℕ}
  (hn : 2 * e₁ + 2 * e₂ = n) (hs : 2 * d + s = n) (h : i + j = s)
  (v₁ : ∀ i, 2 * e₁ < i → Subsingleton (H ℓ Z₁ i)) (v₂ : ∀ i, 2 * e₂ < i → Subsingleton (H ℓ Z₂ i)) (x : H ℓ Z₁ i) (y : H ℓ Z₂ j)

include S hn v₁ v₂

theorem term_zero (k : ℕ) (hk : k ≤ 2 * d) (ne : k + 2 * e₁ ≠ i + 2 * d) :
    adicCupProduct _ hs ((-1 : ℚ_[ℓ]) ^ k • ∑ p, adicCupProduct _ (Nat.add_sub_cancel' hk) (pull (p₂ ≫ a) k (D.e k p)) (pull (p₁ ≫ b) _ (D.e' k p)))
      (adicCupProduct _ h (pull p₁ i x) (pull p₂ j y)) = 0 := by
  rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro p _
  rw [← pull_pull p₂ a, ← pull_pull p₁ b, shuffle S _ _ _ rfl rfl (by omega), ← S.pull_cup, ← S.pull_cup]
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [(v₁ _ (by omega)).elim (adicCupProduct _ rfl (pull b _ (D.e' k p)) x) 0, map_zero, map_zero, LinearMap.zero_apply, smul_zero]
  · rw [(v₂ _ (by omega)).elim (adicCupProduct _ rfl (pull a k (D.e k p)) y) 0, map_zero, map_zero, smul_zero]

theorem diag_zero (ne : ∀ k ≤ 2 * d, k + 2 * e₁ ≠ i + 2 * d) : adicCupProduct _ hs (D.diag (p₂ ≫ a) (p₁ ≫ b)) (adicCupProduct _ h (pull p₁ i x) (pull p₂ j y)) = 0 := by
  rw [Dual.diag, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => term_zero S D b a p₁ p₂ hn hs h v₁ v₂ x y k (Nat.le_of_lt_succ k.2) (ne _ (Nat.le_of_lt_succ k.2))

end diag

variable (h : Hyper ℓ Qb) {f : X ⟶ Sp Qb} {y : Y ⟶ Sp Qb} {w : W ⟶ Sp Qb}

def pairing (y : Y ⟶ Sp Qb) {i j : ℕ} (h₁ : i + j = 2 * d) (z : H ℓ Y j) : Total ℓ Y →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  integral h d y ∘ₗ (adicCupProduct _ h₁).flip z ∘ₗ DirectSum.component ℚ_[ℓ] ℕ (H ℓ Y) i

theorem pairing_apply {i j : ℕ} (h₁ : i + j = 2 * d) (z : H ℓ Y j) (v : Total ℓ Y) :
    pairing h y h₁ z v = integral h d y (adicCupProduct _ h₁ (DirectSum.component ℚ_[ℓ] ℕ (H ℓ Y) i v) z) := by
  rw [pairing, app, app, LinearMap.flip_apply]

theorem pushPull_lof (a : Z ⟶ X) (b : Z ⟶ Y) {i k : ℕ} (hk : i + 2 * d = k + 2 * e) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) k (push h e d y b i k (pull a i x)) := by
  obtain rfl : k = i + 2 * d - 2 * e := by omega
  rw [totalPushPull, DirectSum.toModule_lof, if_pos (by omega), app, app]

theorem roof_lof_eq_zero_of_lt (a : Z ⟶ X) (b : Z ⟶ Y) {i : ℕ} (hk : i + 2 * d < 2 * e) (x : H ℓ X i) : totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = 0 := by
  rw [totalPushPull, DirectSum.toModule_lof, if_neg (by omega), LinearMap.zero_apply]

attribute [local irreducible] totalPushPull pairing integral push

theorem pairing_ne (a : Z ⟶ X) (b : Z ⟶ Y) {i i' j : ℕ} (h₁ : i' + j = 2 * d) (ne : i + j ≠ 2 * e) (x : H ℓ X i) (z : H ℓ Y j) :
    pairing h y h₁ z (totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) = 0 := by
  by_cases c : i + 2 * d < 2 * e
  · rw [roof_lof_eq_zero_of_lt h a b c, map_zero]
  · rw [pushPull_lof h a b (k := i + 2 * d - 2 * e) (by omega), pairing_apply, DirectSum.component.of, dif_neg (by omega), map_zero, LinearMap.zero_apply,
      map_zero]

theorem push_spec (P : St_push) (hy : IsVariety d y) (b : Z ⟶ Y) {i i' j : ℕ} (h₁ : i' + j = 2 * d) (h₂ : i + j = 2 * e) (x : H ℓ Z i) (z : H ℓ Y j) :
    integral h d y (adicCupProduct _ h₁ (push h e d y b i i' x) z) = integral h e (b ≫ y) (adicCupProduct _ h₂ x (pull b j z)) :=
  ((((P ℓ h).2 d Y Z y b hy).2 e i i' (by omega) _).2 rfl) j h₁ h₂ x z

theorem pairing_eq (P : St_push) (hy : IsVariety d y) (a : Z ⟶ X) (b : Z ⟶ Y) {i i' j : ℕ} (h₁ : i' + j = 2 * d) (h₂ : i + j = 2 * e) (x : H ℓ X i)
    (z : H ℓ Y j) : pairing h y h₁ z (totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) = integral h e (b ≫ y) (adicCupProduct _ h₂ (pull a i x) (pull b j z)) := by
  rw [pushPull_lof h a b (k := i') (by omega), pairing_apply, DirectSum.component.lof_self, push_spec h P hy b h₁ h₂]

theorem comp_ne (a₁ : Z₁ ⟶ X) (b₁ : Z₁ ⟶ Y) (a₂ : Z₂ ⟶ Y) (b₂ : Z₂ ⟶ W) {i i' j : ℕ} (h₁ : i' + j = 2 * d') (ne : i + j + 2 * d ≠ 2 * e₁ + 2 * e₂)
    (x : H ℓ X i) (z : H ℓ W j) : pairing h w h₁ z ((totalPushPull h e₂ d' w a₂ b₂ ∘ₗ totalPushPull h e₁ d y a₁ b₁) (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) = 0 := by
  rw [LinearMap.comp_apply]
  by_cases c : i + 2 * d < 2 * e₁
  · rw [roof_lof_eq_zero_of_lt h a₁ b₁ c, map_zero, map_zero]
  · rw [pushPull_lof h a₁ b₁ (k := i + 2 * d - 2 * e₁) (by omega), pairing_ne h a₂ b₂ h₁ (by omega)]

theorem vanish (duality : St_duality) (hy : IsVariety d y) {i : ℕ} (hi : 2 * d < i) (v : H ℓ Y i) : v = 0 := by
  have : (LinearMap.id : H ℓ Y i →ₗ[ℚ_[ℓ]] H ℓ Y i) = 0 :=
    ((duality ℓ d Y y hy).2.2.1 Y (𝟙 Y) i).unique (fun j e => absurd e (by omega)) fun j e => absurd e (by omega)
  rw [← LinearMap.id_apply (R := ℚ_[ℓ]) v, this, LinearMap.zero_apply]

theorem ext (duality : St_duality) (P : St_push) (hy : IsVariety d y) (u u' : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y)
    (c : ∀ (i i' j : ℕ) (h₁ : i' + j = 2 * d) x z, pairing h y h₁ z (u (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) = pairing h y h₁ z (u' (lof ℚ_[ℓ] ℕ (H ℓ X) i x))) :
    u = u' := by
  refine DirectSum.linearMap_ext ℚ_[ℓ] fun i => LinearMap.ext fun x => DirectSum.ext_component ℚ_[ℓ] fun i' => sub_eq_zero.1 ?_
  by_cases hi : i' ≤ 2 * d
  · refine (duality ℓ d Y y hy).2.1 _ _ (Nat.add_sub_cancel' hi) _ fun z => ?_
    rw [(P ℓ h).1, map_sub, LinearMap.sub_apply, map_sub, ← pairing_apply, ← pairing_apply, LinearMap.comp_apply, LinearMap.comp_apply, c, sub_self,
      zero_smul]
  · exact vanish duality hy (by omega) _

theorem prime_eq (sheets : SheetsOfFiniteMap) (prime : St_prime) (P : St_push) {z : Z ⟶ Sp Qb} (hz : IsPrime e z) (x : H ℓ Z (2 * e)) :
    primeTrace ℓ e z x = integral h e z x • prod e fun _ => h.h e := by
  rw [← trace_eq sheets prime hz, (P ℓ h).1]

def IsRationalCorrespondence (e d : ℕ) (f : X ⟶ Sp Qb) (y : Y ⟶ Sp Qb) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y) : Prop :=
  ∃ (C : Cycle e y) (a : ∀ j, C.Z j ⟶ X) (q : C.I → ℚ), (∀ j, a j ≫ f = C.ι j ≫ y) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h),
    u ℓ h = ∑ j, (q j : ℚ_[ℓ]) • totalPushPull h e d y (a j) (C.ι j)

theorem IsRationalCorrespondence.algebraic {u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y} (hu : IsRationalCorrespondence e d f y @u) {r : ℤ} (hr : e + r = d) :
    IsAlgebraicOf r d f y @u := by
  obtain ⟨C, a, q, ha, hu⟩ := hu
  exact ⟨e, C, a, q, ha, fun _ => hr, hu⟩

theorem of_cycles (ring : Cup) (duality : St_duality) (P : St_push) (hy : IsVariety d y) (a : T ⟶ X) (b : T ⟶ Y) {t : T ⟶ Sp Qb}
    (ha : a ≫ f = t) (hb : b ≫ y = t) {J : Type} [Fintype J] (C : J → Cycle e t) (q : ∀ j, (C j).I → ℚ)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y)
    (hu₀ : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h) (i i' j : ℕ) (h₁ : i' + j = 2 * d), i + j ≠ 2 * e → ∀ x z, pairing h y h₁ z (u ℓ h (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) = 0)
    (hu : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h) (i i' j : ℕ) (h₁ : i' + j = 2 * d) (h₂ : i + j = 2 * e) x z, pairing h y h₁ z (u ℓ h (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) =
      ∑ k, ∑ m, (q k m : ℚ_[ℓ]) * integral h e ((C k).ι m ≫ t) (pull ((C k).ι m) _ (adicCupProduct _ h₂ (pull a i x) (pull b j z)))) : IsRationalCorrespondence e d f y @u := by
  have pr (j : J) (m : (C j).I) : IsPrime e (((C j).ι m ≫ b) ≫ y) := by
    rw [Category.assoc, hb]
    exact (C j).prime m
  refine ⟨{ I := Σ j, (C j).I, Z := fun s => (C s.1).Z s.2, ι := fun s => (C s.1).ι s.2 ≫ b, prime := fun s => pr s.1 s.2 },
    fun s => (C s.1).ι s.2 ≫ a, fun s => q s.1 s.2, fun s => by simp only [Category.assoc, ha, hb], fun ℓ _ h => ?_⟩
  refine Eq.trans ?_ (Fintype.sum_sigma' fun j m => (q j m : ℚ_[ℓ]) • totalPushPull h e d y ((C j).ι m ≫ a) ((C j).ι m ≫ b)).symm
  refine ext h duality P hy _ _ fun i i' j h₁ x z => ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, smul_app, smul_mul]
  by_cases h₂ : i + j = 2 * e
  · rw [hu ℓ h i i' j h₁ h₂]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    rw [pairing_eq h P hy _ _ h₁ h₂, Category.assoc, hb, (ring ℓ).pull_cup, pull_pull _ a, pull_pull _ b]
  · rw [hu₀ ℓ h i i' j h₁ h₂]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_).symm
    rw [pairing_ne h _ _ h₁ h₂, mul_zero]

theorem of_sum {J : Type} [Fintype J] (q : J → ℚ) (v : J → ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y)
    (hv : ∀ j, IsRationalCorrespondence e d f y (@v j)) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y)
    (hu : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u ℓ h = ∑ j, (q j : ℚ_[ℓ]) • v j ℓ h) : IsRationalCorrespondence e d f y @u := by
  choose C a r ha hC using hv
  refine ⟨{ I := Σ j, (C j).I, Z := fun s => (C s.1).Z s.2, ι := fun s => (C s.1).ι s.2, prime := fun s => (C s.1).prime s.2 },
    fun s => a s.1 s.2, fun s => q s.1 * r s.1 s.2, fun s => ha s.1 s.2, fun ℓ _ i => ?_⟩
  refine Eq.trans ?_ (Fintype.sum_sigma _).symm
  rw [hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_smul, Rat.cast_mul]

theorem product_integral (sheets : SheetsOfFiniteMap) (prime : St_prime) (product : St_product) (P : St_push) {z₁ : Z₁ ⟶ Sp Qb} {z₂ : Z₂ ⟶ Sp Qb}
    (q₁ : IsPrime e₁ z₁) (q₂ : IsPrime e₂ z₂) {n : ℕ} (hn : e₁ + e₂ = n) : ∃ (T : Scheme.{0}) (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂) (r : ℚ),
      p₁ ≫ z₁ = p₂ ≫ z₂ ∧ IsPrime n (p₁ ≫ z₁) ∧ r ≠ 0 ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) (c : 2 * e₁ + 2 * e₂ = 2 * n) x x',
        primeTrace ℓ n (p₁ ≫ z₁) (adicCupProduct _ c (pull p₁ _ x) (pull p₂ _ x')) = (r * integral h e₁ z₁ x * integral h e₂ z₂ x') • prod n fun _ => h.h n := by
  subst hn
  obtain ⟨pP, r, hr, hP⟩ := product Qb e₁ e₂ Z₁ Z₂ _ _ q₁ q₂
  exact ⟨_, _, _, r, pullback.condition, pP, hr, fun ℓ _ h _ x x' =>
    (hP ℓ cast_ne).2 h x x' _ _ (prime_eq h sheets prime P q₁ x) (prime_eq h sheets prime P q₂ x')⟩

end GradedCompositionPairing

end MainClauses.ArithmeticGeometry.Chow
