import Gln.Results.AllFields.ProperCorrespondences.GenericallyEtale
import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowGysinMap
import Gln.Results.Clauses.Motives.Chow.DegreeZeroCorrespondences

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Multi

open Chow (H adicCupProduct pull component primeTrace Hyper HasDegree)

variable {W X X' Y Z P P' : Scheme.{0}}

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct Chow.totalPushPull Chow.trace primeTrace Chow.push

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}

open Chow.Duality

theorem degree {φ : Z ⟶ Space Qb d} (hz : Chow.IsPure d (φ ≫ Space.π Qb d)) (g : Generic φ) (D : irreducibleComponents Z) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : H ℓ (Space Qb d) (2 * d),
      primeTrace ℓ d (component D ≫ φ ≫ Space.π Qb d) (pull (component D ≫ φ) _ a) = (n : ℚ_[ℓ]) • a := by
  obtain ⟨fin, pr, -⟩ := (Chow.st_sheets Qb d Z).2 _ hz
  obtain ⟨V, ne, et, dense⟩ := g
  have := Space.isProper Qb d
  have := Chow.Model.proper hz.1
  have : IsProper φ := .of_comp φ (Space.π Qb d)
  obtain ⟨n, hn, pos⟩ := (Chow.st_degreeAt Qb d _ (component D ≫ φ)).2.2 V ne (Chow.Sheets.etale hz.1 V D)
  exact ⟨n, pos (Chow.Sheets.nonempty D (Chow.Sheets.meets D dense)),
    ((Chow.Leaves.prime Qb ℓ cast_ne d _).1 _ (pr D)).1 _ (Category.assoc _ _ _) n hn⟩

variable {φ : X ⟶ Space Qb d} (hf : IsVariety d (φ ≫ Space.π Qb d)) (g : Generic φ) {b : Z ⟶ X} [Surjective b]
  (hz : Chow.IsPure d ((b ≫ φ) ≫ Space.π Qb d)) (g' : Generic (b ≫ φ))

include hf g hz g'

theorem eq_zero_top (w : H ℓ X (2 * d)) (C : irreducibleComponents X) (h : ∀ C' ≠ C, pull (component C') _ w = 0)
    (hw : Chow.trace ℓ d ((b ≫ φ) ≫ Space.π Qb d) (pull b _ w) = 0) : pull (component C) _ w = 0 := by
  obtain ⟨-, pr, op, -⟩ := (Chow.st_sheets Qb d X).2 _ (isPure hf)
  replace op := op hf.1
  have := Chow.Sheets.finite hz.1
  have := Fintype.ofFinite (irreducibleComponents Z)
  obtain ⟨m, pos, hm⟩ := degree (ℓ := ℓ) (isPure hf) g C
  obtain ⟨a, ha⟩ : ∃ a, pull (component C) _ w = pull (component C ≫ φ) _ a :=
    ⟨(m : ℚ_[ℓ])⁻¹ • primeTrace ℓ d _ (pull (component C) _ w), ((Chow.Leaves.prime Qb ℓ cast_ne d _).1 _ (pr C)).2.2.1.1
      (by rw [hm, smul_inv_smul₀ (Nat.cast_ne_zero.2 pos.ne')])⟩
  have term (D : irreducibleComponents Z) : ∃ n : ℕ, ((∃ z ∈ D.1, b z ∈ C.1) → 0 < n) ∧
      primeTrace ℓ d (component D ≫ (b ≫ φ) ≫ Space.π Qb d) (pull (component D) _ (pull b _ w)) = (n : ℚ_[ℓ]) • a := by
    obtain ⟨C', hC, sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ (D.2.1.image b b.continuous.continuousOn)
    have o := op ⟨C', hC⟩
    obtain ⟨c, hc⟩ : ∃ c, c ≫ component ⟨C', hC⟩ = component D ≫ b :=
      ⟨IsOpenImmersion.lift (component ⟨C', hC⟩) (component D ≫ b) (by
        rw [range_component]
        rintro _ ⟨z, rfl⟩
        exact sub ⟨_, (range_component D).le ⟨z, rfl⟩, (Scheme.Hom.comp_apply _ _ _).symm⟩), IsOpenImmersion.lift_fac _ _ _⟩
    rw [← pull_comp, ← hc, pull_comp]
    by_cases e : ⟨C', hC⟩ = C
    · subst e
      obtain ⟨n, pos', hn⟩ := degree (ℓ := ℓ) hz g' D
      exact ⟨n, fun _ => pos', by rw [ha, ← pull_comp, ← Category.assoc c, hc, Category.assoc (component D) b φ, hn]⟩
    · refine ⟨0, fun ⟨z, h₁, h₂⟩ => (e ((component_cover op (b z)).unique ((range_component _).ge (sub ⟨z, h₁, rfl⟩)) ((range_component _).ge h₂))).elim, ?_⟩
      rw [h _ e, map_zero, map_zero, Nat.cast_zero, zero_smul]
  choose n hn hn' using term
  rw [trace_apply, Finset.sum_congr rfl fun D _ => hn' D, ← Finset.sum_smul, ← Nat.cast_sum] at hw
  obtain ⟨x, hx⟩ := C.2.1.nonempty
  obtain ⟨z, rfl⟩ := b.surjective x
  obtain ⟨D, hD⟩ := Chow.Sheets.exists_mem z
  have lt := (hn D ⟨z, hD, hx⟩).trans_le (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ D))
  rw [ha, (smul_eq_zero.1 hw).resolve_left (Nat.cast_ne_zero.2 lt.ne'), map_zero]

theorem eq_zero {i : ℕ} (x : H ℓ X i) (hx : Chow.gysin ℓ d (φ ≫ Space.π Qb d) b i (pull b i x) = 0) : x = 0 := by
  rcases Nat.lt_or_ge (2 * d) i with lt | le
  · exact ((EtaleCohomologyTheory.W_fin (l := ℓ) _ d hf.sp).2 i lt).elim _ _
  obtain ⟨j, h⟩ := Nat.exists_eq_add_of_le le
  replace h := h.symm
  have S := Chow.st_cup ℓ
  obtain ⟨fin, -, op, -⟩ := (Chow.st_sheets Qb d X).2 _ (isPure hf)
  replace op := op hf.1
  have := Fintype.ofFinite (irreducibleComponents X)
  have spec : Chow.IsGysin d (φ ≫ Space.π Qb d) b (Chow.gysin ℓ d _ b i) := Classical.epsilon_spec ((Chow.Leaves.duality ℓ d X _ hf).2.2.1 Z b i).exists
  refine eq_zero_of_parts S _ op (component_cover op) x fun C => cup_nondeg S (sp_comp hf.sp (finiteEtale_component (op C))) h _ fun y => ?_
  have e := eq_zero_top hf g hz g' (adicCupProduct _ h x (tr (component C) j y)) C
    (fun C' ne => by rw [S.pull_cup, pull_tr_ne hf.sp op ne, map_zero])
    (by rw [S.pull_cup, Category.assoc, ← spec j h, hx, LinearMap.map_zero₂, map_zero])
  rwa [S.pull_cup, pull_tr_self hf.sp op] at e

theorem bijective (h : Hyper ℓ Qb) : Function.Bijective (Chow.totalPushPull h d d (φ ≫ Space.π Qb d) b b) := by
  have := Chow.Category.finite_total (ℓ := ℓ) hf
  have e : Chow.totalPushPull h d d (φ ≫ Space.π Qb d) b b = DirectSum.lmap fun i => Chow.gysin ℓ d (φ ≫ Space.π Qb d) b i ∘ₗ pull b i :=
    Chow.Category.total_ext fun i x => by
      rw [Chow.Category.pushPull_lof_of_dim_eq h rfl, ((Chow.st_push Chow.st_cup Chow.Leaves.duality ℓ h).2 d X Z _ b hf).1 i, DirectSum.lmap_lof, LinearMap.comp_apply]
  have inj : Function.Injective (Chow.totalPushPull h d d (φ ≫ Space.π Qb d) b b) := by
    rw [e]
    exact (DirectSum.lmap_injective _).2 fun i => (injective_iff_map_eq_zero _).2 fun x hx =>
      eq_zero hf g hz g' x (by rwa [LinearMap.comp_apply] at hx)
  exact ⟨inj, LinearMap.surjective_of_injective inj⟩

end Multi

end MainClauses.ArithmeticGeometry.ProperChow
