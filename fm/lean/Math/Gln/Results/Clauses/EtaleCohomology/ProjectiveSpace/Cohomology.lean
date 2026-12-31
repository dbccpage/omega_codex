import Gln.Results.Clauses.EtaleCohomology.ProjectiveSpace.StandardHyperplane
import Gln.Results.Clauses.EtaleCohomology.ProjectiveSpace.AcyclicComplement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow

namespace SpaceAux

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)

include hΛ hl

omit [IsAlgClosed κ] in
theorem good (n : ℕ) : Good Λ n (Space.π κ n) :=
  ⟨DeRhamComparison.smooth_proj κ n, Space.isProper κ n, properBaseChange_projSpace (n := l ^ k) (by rw [Nat.cast_pow]; exact (pow_ne_zero k hl).isUnit) n⟩

theorem exists_perfect (n : ℕ) : ∃ t : EtaleHypercohomology (done Λ (Space κ n)) (2 * n) →ₗ[Λ] Λ, Perfect t ∧ Function.Bijective t := by
  obtain ⟨t, ht, -⟩ := poincare (Λ := Λ) hl n
  have := DeRhamComparison.integral_proj κ n
  exact ⟨_, ht _ (good hl n), bijective_of_perfect (ht _ (good hl n))⟩

theorem restrict_standard {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (h : IsStandard ι) (a : ℤ) :
    (a ≠ 2 * n + 2 → Function.Injective (puL Λ ι a)) ∧ (a ≠ 2 * n + 1 → Function.Surjective (puL Λ ι a)) := by
  have := closed_of_standard h
  obtain ⟨j, _, hr⟩ := exists_chart h
  obtain ⟨t, ht, -⟩ := exists_perfect (Λ := Λ) hl (n + 1)
  obtain ⟨J, e, he, hJ⟩ := exists_ext j ht
  have van (c : ℤ) (hc : c ≠ 2 * n + 2) : Subsingleton (EtaleHypercohomology J c) :=
    hJ c (2 * n + 2 - c) (by push_cast; omega) (affine hl _ (by omega) _ _ _ _ (isAff_spec κ (Fin (n + 1))))
  exact ⟨fun ha => (restrict ι hr he a).1 (van a ha), fun ha => (restrict ι hr he a).2 (van _ (by omega))⟩

theorem bijective_standard {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (h : IsStandard ι) (a : ℤ) (ha : a ≤ 2 * n) :
    Function.Bijective (puL Λ ι a) :=
  ⟨(restrict_standard hl h a).1 (by omega), (restrict_standard hl h a).2 (by omega)⟩

variable (std : ∀ n, ∃ ι : Space κ n ⟶ Space κ (n + 1), IsStandard ι)

include std

theorem vanish (n : ℕ) (a : ℤ) (h : Odd a ∨ a < 0 ∨ 2 * n < a) : Subsingleton (EtaleHypercohomology (done Λ (Space κ n)) a) := by
  have outer (n : ℕ) (h : a < 0 ∨ 2 * n < a) : Subsingleton (EtaleHypercohomology (done Λ (Space κ n)) a) := by
    rcases h with h | h
    · exact subsingleton_of_forall_eq 0 (sheaf_cohomology_neg_eq_zero _ a h)
    · exact (good hl n).cd hl _ a h
  rcases h with ⟨c, hc⟩ | h
  · induction n with
    | zero => exact outer 0 (by omega)
    | succ n ih =>
      obtain ⟨ι, hι⟩ := std n
      exact ((restrict_standard hl hι a).1 (by omega)).subsingleton
  · exact outer n h

theorem line (n i : ℕ) (h : i ≤ n) : Nonempty (EtaleHypercohomology (done Λ (Space κ n)) (2 * i) ≃ₗ[Λ] Λ) := by
  induction n, h using Nat.le_induction with
  | base =>
    obtain ⟨t, -, ht⟩ := exists_perfect (Λ := Λ) hl i
    exact ⟨LinearEquiv.ofBijective t ht⟩
  | succ n h ih =>
    obtain ⟨ι, hι⟩ := std n
    obtain ⟨e⟩ := ih
    exact ⟨(LinearEquiv.ofBijective _ (bijective_standard hl hι _ (by omega))).trans e⟩

theorem lefschetz (i n : ℕ) (hi : i + 1 ≤ n) (b : ℤ) (h : 2 + 2 * (i : ℤ) = b) (x : EtaleHypercohomology (done Λ (Space κ n)) 2) (hx : ∀ y, ∃ c : Λ, y = c • x) :
    Function.Bijective fun y : EtaleHypercohomology (done Λ (Space κ n)) (2 * i) => x.comp y (𝟙 _) b := by
  induction n, hi using Nat.le_induction with
  | base =>
    obtain rfl : b = 2 * ((i + 1 : ℕ) : ℤ) := by push_cast; omega
    obtain ⟨t, ht, hb⟩ := exists_perfect (Λ := Λ) hl (i + 1)
    obtain ⟨e⟩ := line (Λ := Λ) hl std (i + 1) i (by omega)
    obtain ⟨v, hv⟩ := (ht (done Λ _) 0 0 (2 * i) 2 h).2 e.toLinearMap
    obtain ⟨c, rfl⟩ := hx v
    have key (y) : c * t (x.comp y (𝟙 _) _) = e y := by
      have := LinearMap.congr_fun hv y
      change t ((c • x).act y _ h) = e y at this
      rwa [DerivedArrowOver.smul_act _ _ _ h, DerivedArrowOver.act_id_map _ _ h, map_smul, smul_eq_mul] at this
    refine ⟨fun y y' hy => e.injective ?_, fun z => ⟨(t z * c) • e.symm 1, hb.1 ?_⟩⟩
    · rw [← key, ← key]
      exact congrArg (fun w => c * t w) hy
    · beta_reduce
      rw [DerivedArrowOver.comp_smul, map_smul, smul_eq_mul, mul_assoc, key, e.apply_symm_apply, mul_one]
  | succ n hn ih =>
    obtain ⟨ι, hι⟩ := std n
    have h₀ := ih (puL Λ ι 2 x) fun y => by
      obtain ⟨y, rfl⟩ := (bijective_standard (Λ := Λ) hl hι 2 (by omega)).2 y
      obtain ⟨c, rfl⟩ := hx y
      exact ⟨c, map_smul _ _ _⟩
    have h₁ := h₀.comp (bijective_standard (Λ := Λ) hl hι (2 * i) (by omega))
    rw [← Function.Bijective.of_comp_iff' (bijective_standard (Λ := Λ) hl hι b (by omega))]
    convert h₁ using 1
    funext y
    exact puL_mul ι h x y

end SpaceAux

open SpaceAux in
theorem st_space (maps : St_maps) : All SpaceLevel := by
  intro Λ _ l k _ κ _ _ hl n
  have std := (maps κ).2.2.2
  refine ⟨good hl n, vanish hl std n, line hl std n, fun ι hι => bijective_standard hl hι, ?_⟩
  rintro x hx i hi a b rfl h
  exact lefschetz hl std i n hi b h x hx

end MainClauses.ArithmeticGeometry.Chow
