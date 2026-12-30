import Gln.Results.Clauses.Motives.ChowCohomology.Excision

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow

namespace GraphClass

variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {X S Y : Scheme.{0}}

theorem point_zero {m : ℤ} (hm : m ≠ 0) (z : EtaleHypercohomology (done Λ (Sp κ)) m) : z = 0 := by
  rcases hm.lt_or_gt with h | h
  · exact (subsingleton_HH_single_of_neg _ m h).elim _ _
  · exact ((isLE_iff_hypercohomology (done Λ (Sp κ)) 0).1 inferInstance m h).elim _ _

theorem exists_integral [IsQuasiCompactSeparated S] {f : X ⟶ Sp κ} (pbc : UniversalPushforwardBaseChange Λ f) {g : S ⟶ Sp κ} {p₁ : Y ⟶ X} {p₂ : Y ⟶ S} (sq : IsPullback p₁ p₂ f g) {e : ℤ}
    (cd : ∀ n, e < n → Subsingleton (EtaleHypercohomology (done Λ X) n)) (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) :
    ∃ I : ∀ n m : ℤ, -e + n = m → (EtaleHypercohomology (done Λ Y) n →ₗ[Λ] EtaleHypercohomology (done Λ S) m),
      (∀ {i j m : ℤ} (i' : ℤ) {m' : ℤ} (h : i + j = m) (hi : -e + i = i') (hm : -e + m = m') (z : EtaleHypercohomology (done Λ Y) i) (y : EtaleHypercohomology (done Λ S) j),
        I m m' hm (z.comp (puL Λ p₂ j y) (𝟙 Y) m) = (I i i' hi z).comp y (𝟙 S) m') ∧
      (∀ h x, I e 0 h (puL Λ p₁ e x) = t x • DerivedArrowOver.id _) ∧ ∀ n m h, m ≠ 0 → ∀ x, I n m h (puL Λ p₁ n x) = 0 := by
  obtain ⟨P, φ, -, push⟩ := DerivedArrowOver.exists_push f (done Λ X) 0
  obtain ⟨τ, hτ⟩ := exists_top_arrow P e ((isLE_iff_hypercohomology P e).2 fun n hn =>
    have := cd n hn; (push.acyc n n (zero_add n)).1.subsingleton) (t ∘ₗ φ.actLinearMap e e)
  obtain ⟨φ', change⟩ := exists_isBC sq φ (DerivedArrowOver.u p₁) (DerivedArrowOver.cartesianArrow g P) (Loc.isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have push' := pbc.baseChangeAlong_of_properBaseChange g φ' φ _ _ change (Loc.bdd_one X) push
  obtain ⟨τ', hτ'⟩ := DerivedArrowOver.exists_sq τ (DerivedArrowOver.u g) (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨trG push' τ', fun _ _ h hi hm => trG_projection_formula push' τ' h hi hm, fun h x => ?_, fun n m h hm x => ?_⟩ <;>
    rw [← trG_baseChange push push' sq.w.symm change.w hτ' h x]
  · obtain ⟨w, rfl⟩ := (push.acyc e e (zero_add e)).2 x
    rw [trG_act, DerivedArrowOver.act_id_map _ _ h, hτ, map_smul, puL_one]
    rfl
  · rw [point_zero hm (trG _ _ _ _ _ _), map_zero]

def mul {i : ℤ} (x : EtaleHypercohomology (done Λ Y) i) (j m : ℤ) (h : i + j = m) : EtaleHypercohomology (done Λ Y) j →ₗ[Λ] EtaleHypercohomology (done Λ Y) m where
  toFun z := x.comp z (𝟙 Y) m
  map_add' _ _ := DerivedArrowOver.comp_add _ _ _ _ _
  map_smul' _ _ := DerivedArrowOver.comp_smul _ _ _ _ _

theorem mul_apply {i : ℤ} (x : EtaleHypercohomology (done Λ Y) i) (j m : ℤ) (h : i + j = m) (z) : mul x j m h z = x.comp z (𝟙 Y) m := rfl

end GraphClass

open GraphClass in
theorem st_graphClass (vanish : St_vanish) : All GraphClass := by
  classical
  intro Λ _ l k _ κ _ _ hl d X S Y U f good b _ _ p₁ p₂ sq γ h₁ h₂ j _ hj t ι _ x x' s gen dual η hη
  have := good.pr
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsQuasiCompactSeparated S := IsQuasiCompactSeparated.of_hom b
  have : IsSeparated p₂ := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : IsClosedImmersion γ := by
    have : IsClosedImmersion (γ ≫ p₂) := by rw [h₂]; infer_instance
    exact .of_comp γ p₂
  have cd : ∀ n : ℤ, 2 * d < n → Subsingleton (EtaleHypercohomology (done Λ X) n) := good.cd hl _
  obtain ⟨I, proj, top, low⟩ := exists_integral good.pbc sq cd t
  let part (i : ℕ) (p : ι i) : EtaleHypercohomology (done Λ Y) (2 * d) →ₗ[Λ] EtaleHypercohomology (done Λ S) (2 * d - i) :=
    I (2 * d - i + 2 * d) _ (by omega) ∘ₗ mul (puL Λ p₁ _ (x' i p)) _ _ rfl
  let L : EtaleHypercohomology (done Λ Y) (2 * d) →ₗ[Λ] EtaleHypercohomology (done Λ Y) (2 * d) :=
    ∑ i ∈ Finset.range (2 * d + 1), ∑ p, mul (puL Λ p₁ _ (x i p)) _ _ (by omega) ∘ₗ puL Λ p₂ _ ∘ₗ part i p
  have hL (z) : L z = ∑ i ∈ Finset.range (2 * d + 1), ∑ p, box p₁ p₂ (x i p) (part i p z) (2 * d) (by omega) := by
    simp only [L, LinearMap.sum_apply]
    rfl
  have split (i : ℕ) (p : ι i) (i₀ : ℕ) (q : ι i₀) (y : EtaleHypercohomology (done Λ S) (2 * d - i₀)) (a a' : ℤ) (ha : (2 * d : ℤ) - i + i₀ = a) (ha' : -(2 * d : ℤ) + a = a') :
      part i p (box p₁ p₂ (x i₀ q) y (2 * d) (add_sub_cancel _ _)) =
        (I a a' ha' (puL Λ p₁ a ((x' i p).comp (x i₀ q) (𝟙 X) a (Category.id_comp _) ha))).comp y (𝟙 S) (2 * d - i) (Category.id_comp _) (by rw [← ha', ← ha]; ring) := by
    rw [← proj a' (j := 2 * d - i₀) (m := 2 * d - i + 2 * d) (m' := 2 * d - i) (by omega) ha' (by omega), puL_mul _ ha,
      DerivedArrowOver.comp_assoc (fg := 𝟙 Y) (b := 2 * d) _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) ha (by omega) (by omega)]
    rfl
  have boxes (z) (hz : z ∈ Submodule.span Λ {w | ∃ (i : ℕ) (_ : i ≤ 2 * d) (q : ι i) (n : ℤ) (h : i + n = 2 * d) (y : EtaleHypercohomology (done Λ S) n),
      w = box p₁ p₂ (x i q) y (2 * d) h}) : L z = s • z := by
    refine LinearMap.eqOn_span (g := s • LinearMap.id) ?_ hz
    rintro _ ⟨i₀, hi₀, q, n, h, y, rfl⟩
    obtain rfl : n = 2 * d - i₀ := by omega
    rw [LinearMap.smul_apply, LinearMap.id_apply, hL, Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.2 (by omega)), Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
    · rw [split i₀ q i₀ q y (2 * d) 0 (by omega) (by omega), top, dual i₀ hi₀, ite_eq_left rfl, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, box, map_smul, DerivedArrowOver.comp_smul]
      rfl
    · intro p _ hp
      rw [split i₀ p i₀ q y (2 * d) 0 (by omega) (by omega), top, dual i₀ hi₀, ite_eq_right hp, zero_smul, DerivedArrowOver.zero_comp, box, map_zero, DerivedArrowOver.comp_zero]
    · intro i _ hi
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [split i p i₀ q y _ _ rfl rfl, low _ _ _ (by omega), DerivedArrowOver.zero_comp, box, map_zero, DerivedArrowOver.comp_zero]
  have kunneth := boxes _ (kunneth_mem_span_box good.pbc sq (2 * d) (fun n hn => cd n (by omega)) ι x s gen (fun i hi r hr p => by
    have := congrArg (t ∘ₗ mul (x' i p) i (2 * d) (by omega)) hr
    simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply, mul_apply, dual i hi] at this
    simpa [mul_comm] using this) (2 * d) η)
  obtain ⟨c, hc⟩ := exists_H0_eq_smul_id_of_isIntegral (I (2 * d) 0 (by omega) η)
  have graph (i : ℕ) (p : ι i) : part i p η = c • puL Λ b _ (x' i p) := by
    have zero := (vanish.1 Y U S j γ fun y => by rw [hj]; exact (em _).symm).1 Λ _ _ (2 * d - i + 2 * d) (by omega) η
      (puL Λ p₁ _ (x' i p) - puL Λ p₂ _ (puL Λ b _ (x' i p))) hη (by rw [map_sub, ← puL_comp, ← puL_comp, h₁, h₂, puL_id, sub_self])
    rw [← mul_apply _ _ _ (by omega), map_sub, sub_eq_zero, mul_apply, mul_apply] at zero
    change I _ _ _ (DerivedArrowOver.comp _ η _ _ _ _) = _
    rw [cup_comm _ _ rfl, Int.negOnePow_even _ ((even_two_mul _).mul_left _), one_smul, zero, proj 0 (by omega) (by omega), hc, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp]
  refine ⟨s ^ (2 * (2 * d + 1)) * c, ?_⟩
  rw [show 4 * d + 3 = 2 * (2 * d + 1) + 1 by omega, pow_succ', mul_smul, ← kunneth, map_smul, mul_smul, hL, kunnethDiagonalClass, Finset.smul_sum (r := c)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [graph, box, box, map_smul, DerivedArrowOver.comp_smul, puL_comp]

end MainClauses.ArithmeticGeometry.Chow
