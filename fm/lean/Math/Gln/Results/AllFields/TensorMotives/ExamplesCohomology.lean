import Gln.Results.Clauses.Motives.HomologicalMotives.ChowMain
import Gln.Results.AllFields.TensorMotives.ExamplesLinearAlgebra

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp IsFiniteEtale)
open CharactersWithLocalConditions (Qb)
open DirectSum (lof)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Example

open Duality (tr cast_ne)
open Category (pullTotal_lof total_ext pullTotal_comp pullTotal_id)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct totalPushPull pullTotal integral push one trace primeTrace gysin

theorem exists_point (R : Type) [CommRing R] (n : ℕ) : ∃ p : Spec (.of R) ⟶ Space R n, p ≫ Space.π R n = 𝟙 _ :=
  (exists_of_coords (a := fun _ => 1) (i := 0) (𝟙 _) isUnit_one).imp fun _ h => h.2

variable {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {d d' e : ℕ} {W X Y Z : Scheme.{0}}

abbrev top (d : ℕ) (z : Z ⟶ Sp Qb) : Total ℓ Z →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := integral h d z ∘ₗ DirectSum.component ℚ_[ℓ] ℕ (H ℓ Z) (2 * d)

theorem top_lof (z : Z ⟶ Sp Qb) (x) : top h d z (lof ℚ_[ℓ] ℕ (H ℓ Z) _ x) = integral h d z x := by
  rw [LinearMap.comp_apply, DirectSum.component.lof_self]

theorem top_ne (z : Z ⟶ Sp Qb) {i : ℕ} (ne : i ≠ 2 * d) (x) : top h d z (lof ℚ_[ℓ] ℕ (H ℓ Z) i x) = 0 := by
  rw [LinearMap.comp_apply, DirectSum.component.of, dite_eq_right ne, map_zero]

theorem cup_one {i : ℕ} (x : H ℓ X i) : adicCupProduct i (add_zero i) x (one ℓ X) = x := by
  rw [(st_cup ℓ).comm _ (zero_add i), (st_cup ℓ).one_cup, mul_zero, pow_zero, one_smul]

theorem integral_push {y : Y ⟶ Sp Qb} (hy : IsVariety d y) (b : Z ⟶ Y) (x) : integral h d y (push h d d y b _ _ x) = integral h d (b ≫ y) x := by
  have := GradedCompositionPairing.push_spec h Leaves.push hy b (add_zero _) (add_zero (2 * d)) x (one ℓ Y)
  rwa [(st_cup ℓ).pull_one, cup_one, cup_one] at this

theorem pullTotal_bijective (a : X ⟶ Y) [IsIso a] : Function.Bijective (pullTotal ℓ a) :=
  Function.bijective_iff_has_inverse.2 ⟨pullTotal ℓ (inv a), fun x => by rw [← LinearMap.comp_apply, ← pullTotal_comp, IsIso.inv_hom_id, pullTotal_id, LinearMap.id_apply],
    fun x => by rw [← LinearMap.comp_apply, ← pullTotal_comp, IsIso.hom_inv_id, pullTotal_id, LinearMap.id_apply]⟩

section point

theorem lof_one (z : Fin 0 → H ℓ X 2) : lof ℚ_[ℓ] ℕ (H ℓ X) 0 (one ℓ X) = lof ℚ_[ℓ] ℕ (H ℓ X) (2 * 0) (prod 0 z) := by
  have key {i : ℕ} (hi : 0 = i) (u : H ℓ X i) (hu : HEq (one ℓ X) u) : lof ℚ_[ℓ] ℕ (H ℓ X) 0 (one ℓ X) = lof ℚ_[ℓ] ℕ (H ℓ X) i u := by
    subst hi
    rw [eq_of_heq hu]
  exact key rfl _ (Product.prod_nil z)

theorem exists_degree {z : Z ⟶ Sp Qb} (hz : IsPure 0 z) : ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) w, integral h 0 z (prod 0 w) = r := by
  obtain ⟨_, pr, -⟩ := (st_sheets Qb 0 Z).2 z hz
  have := Fintype.ofFinite (irreducibleComponents Z)
  choose r hr using fun C => Leaves.degree Qb 0 _ _ (pr C) Fin.elim0
  refine ⟨∑ C, r C, fun ℓ _ h w => smul_left_injective ℚ_[ℓ] (h.top 0).1 ((Push.trace_eq h 0 z _).symm.trans ((Duality.trace_apply z _).trans ?_))⟩
  rw [Rat.cast_sum]
  refine (Finset.sum_congr rfl fun C _ => ?_).trans Finset.sum_smul.symm
  rw [(st_cup ℓ).pull_prod, ← hr C ℓ cast_ne h]
  exact congrArg _ (congrArg _ (Subsingleton.elim _ _))

variable {y : Y ⟶ Sp Qb} [IsIso y] (hy : IsVariety d y) (hd : d = 0)

include hy hd

theorem top_one : top h d y (lof ℚ_[ℓ] ℕ (H ℓ Y) 0 (one ℓ Y)) = 1 := by
  subst hd
  obtain ⟨p, hp⟩ := exists_point Qb 0
  have pr : IsPrime 0 y := ⟨IsIntegral.of_isIso (inv y), Duality.isPure hy⟩
  have w : (y ≫ p) ≫ Space.π Qb 0 = y := by rw [Category.assoc, hp, Category.comp_id]
  have : IsIso ((y ≫ p) ≫ Space.π Qb 0) := w.symm ▸ inferInstance
  have := Space.isProper Qb 0
  have : Etale (Space.π Qb 0) := (Etale.iff_smoothOfRelativeDimension_zero _).2 (DeRhamComparison.smooth_proj Qb 0)
  have := IsProper.of_comp (y ≫ p) (Space.π Qb 0)
  have := Etale.of_comp (y ≫ p) (Space.π Qb 0)
  have := mono_of_mono (y ≫ p) (Space.π Qb 0)
  have deg := (FiniteEtale.degree_at st_degreeAt (y ≫ p) (V := ⊤) hp fun _ _ => trivial).2
  rw [(Nat.card_eq_one_iff_exists (α := {x // x ≫ y ≫ p = p})).2
    ⟨⟨inv y, IsIso.inv_hom_id_assoc _ _⟩, fun x => Subtype.ext ((cancel_mono (y ≫ p)).1 (x.2.trans (IsIso.inv_hom_id_assoc _ _).symm))⟩] at deg
  have e := ((Leaves.prime Qb ℓ cast_ne 0 Y).1 y pr).1 _ w 1 deg (prod 0 fun _ => h.h 0)
  rw [GradedCompositionPairing.prime_eq h st_sheets Leaves.prime Leaves.push pr, Nat.cast_one] at e
  rw [lof_one fun _ => pull (y ≫ p) 2 (h.h 0), top_lof, ← (st_cup ℓ).pull_prod (y ≫ p) 0 fun _ => h.h 0]
  exact smul_left_injective ℚ_[ℓ] (h.top 0).1 e

theorem eq_top (x) : x = top h d y x • lof ℚ_[ℓ] ℕ (H ℓ Y) 0 (one ℓ Y) := by
  obtain ⟨x, rfl⟩ := (pullTotal_bijective y).2 x
  obtain ⟨-, zero, above⟩ := (st_cup ℓ).point Qb
  refine LinearMap.congr_fun (total_ext (f := pullTotal ℓ y) (g := (top h d y).smulRight _ ∘ₗ pullTotal ℓ y) fun i x => ?_) x
  rcases i.eq_zero_or_pos with rfl | pos
  · obtain ⟨c, rfl⟩ := zero x
    rw [map_smul, map_smul, map_smul, LinearMap.comp_apply, pullTotal_lof, (st_cup ℓ).pull_one, LinearMap.smulRight_apply, top_one h hy hd, one_smul]
  · rw [(above i pos).elim x 0, map_zero, map_zero, map_zero]

theorem exists_totalPushPull_eq_smul_id (a b : Z ⟶ Y) {z : Z ⟶ Sp Qb} (hb : b ≫ y = z) (hz : IsPure e z) (he : e = d) :
    ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb), totalPushPull h e d y a b = (r : ℚ_[ℓ]) • .id := by
  subst he hd hb
  refine (exists_degree hz).imp fun r hr ℓ _ h => LinearMap.ext fun x => ?_
  have e : top h 0 y (totalPushPull h 0 0 y a b (lof ℚ_[ℓ] ℕ (H ℓ Y) 0 (one ℓ Y))) = r := by
    rw [lof_one Fin.elim0, Category.pushPull_lof_of_dim_eq h rfl, top_lof, integral_push h hy, (st_cup ℓ).pull_prod, hr]
  rw [eq_top h hy rfl x, map_smul, map_smul, eq_top h hy rfl (totalPushPull h 0 0 y a b _), e, LinearMap.smul_apply, LinearMap.id_apply]

end point

section union

variable (ℓ) in
def trTotal (a : X ⟶ W) : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ W := DirectSum.toModule ℚ_[ℓ] ℕ _ fun i => lof ℚ_[ℓ] ℕ (H ℓ W) i ∘ₗ tr a i

theorem trTotal_lof (a : X ⟶ W) (i : ℕ) (x) : trTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ W) i (tr a i x) := by
  rw [trTotal, DirectSum.toModule_lof, LinearMap.comp_apply]

variable {w : W ⟶ Sp Qb} (hw : IsVariety d w) {a : X ⟶ W} {b : Y ⟶ W} [IsOpenImmersion a] [IsOpenImmersion b] (c : IsCompl (Set.range a) (Set.range b))

include c

theorem fe : IsFiniteEtale a := by
  have : IsClosedImmersion a := .of_isPreimmersion _ ⟨c.compl_eq ▸ b.isOpenEmbedding.isOpen_range⟩
  exact ⟨inferInstance, inferInstance⟩

include hw

theorem pull_tr_self (i : ℕ) (x) : pull (ℓ := ℓ) a i (tr a i x) = x := by
  have e := EtaleCohomologyTheory.W_pull_tr (l := ℓ) w a a Unit (fun _ => 𝟙 _) d hw.sp (Duality.sp_comp hw.sp (fe c)) (fe c)
    (fun _ => Category.id_comp _) (fun p x _ e => ⟨(), (Category.comp_id _).trans ((cancel_mono _).1 e).symm, fun _ _ => rfl⟩) i
  rw [Fintype.sum_unique, EtaleCohomologyTheory.W_pull_id] at e
  exact LinearMap.congr_fun e x

theorem pull_tr_ne (i : ℕ) (x) : pull (ℓ := ℓ) b i (tr a i x) = 0 := by
  have e := EtaleCohomologyTheory.W_pull_tr (l := ℓ) w a b Empty (fun e => e.elim) d hw.sp (Duality.sp_comp hw.sp (fe c.symm)) (fe c) (fun e => e.elim) (fun p x _ e => by
    have pt : Sp Qb := IsLocalRing.closedPoint Qb
    refine (Set.disjoint_left.1 c.disjoint ⟨x pt, rfl⟩ ⟨p pt, ?_⟩).elim
    rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply]) i
  rw [Fintype.sum_empty] at e
  exact LinearMap.congr_fun e x

theorem sum_tr (i : ℕ) (x : H ℓ W i) : tr a i (pull a i x) + tr b i (pull b i x) = x := by
  refine sub_eq_zero.1 (Duality.eq_zero_of_parts (st_cup ℓ) (V := fun t : Bool => t.rec X Y) (fun t => t.rec a b) (fun t => t.rec ‹_› ‹_›) (fun p => ?_) _ (Bool.rec ?_ ?_))
  · by_cases m : p ∈ Set.range a
    · exact ⟨false, m, Bool.rec (fun _ => rfl) fun m' => (Set.disjoint_left.1 c.disjoint m m').elim⟩
    · exact ⟨true, c.compl_eq.le m, Bool.rec (fun m' => (m m').elim) fun _ => rfl⟩
  · exact show pull a i _ = 0 by rw [map_sub, map_add, pull_tr_self hw c, pull_tr_ne hw c.symm, add_zero, sub_self]
  · exact show pull b i _ = 0 by rw [map_sub, map_add, pull_tr_self hw c.symm, pull_tr_ne hw c, zero_add, sub_self]

theorem total_self : pullTotal ℓ a ∘ₗ trTotal ℓ a = .id :=
  total_ext fun i x => by rw [LinearMap.comp_apply, trTotal_lof, pullTotal_lof, pull_tr_self hw c, LinearMap.id_apply]

theorem total_ne : pullTotal ℓ b ∘ₗ trTotal ℓ a = 0 :=
  total_ext fun i x => by rw [LinearMap.comp_apply, trTotal_lof, pullTotal_lof, pull_tr_ne hw c, map_zero, LinearMap.zero_apply]

theorem total_sum : trTotal ℓ a ∘ₗ pullTotal ℓ a + trTotal ℓ b ∘ₗ pullTotal ℓ b = .id := total_ext fun i x => by
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, pullTotal_lof, pullTotal_lof, trTotal_lof, trTotal_lof, ← map_add, sum_tr hw c, LinearMap.id_apply]

theorem top_tr {f : X ⟶ Sp Qb} (ha : a ≫ w = f) (hf : IsVariety d' f) (hd : d' = d) : top h d w ∘ₗ trTotal ℓ a = top h d' f := by
  subst ha hd
  refine DirectSum.linearMap_ext ℚ_[ℓ] fun i => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trTotal_lof, LinearMap.comp_apply (top h d' (a ≫ w))]
  by_cases hi : i = 2 * d'
  · subst hi
    rw [top_lof, top_lof, ← integral_push h hw, ((Leaves.push ℓ h).2 d' W X w a hw).1,
      st_finiteEtale st_cup st_sheets Leaves.hyper Leaves.prime Leaves.duality Leaves.proj st_degreeAt Leaves.graph ℓ d' W X w a hw hf (fe c).1 (fe c).2]
  · rw [top_ne h _ hi, top_ne h _ hi]

end union

include h in
theorem finrank_line (γ : Space Qb 1 ≅ X) : Module.finrank ℚ_[ℓ] (Total ℓ X) = 2 := by
  have S := st_cup ℓ
  obtain ⟨g, -, span⟩ : ∃ g : H ℓ (Space Qb 1) (2 * 1), g ≠ 0 ∧ ∀ x, ∃ c : ℚ_[ℓ], x = c • g := ⟨_, h.top 1⟩
  rw [(LinearEquiv.ofBijective _ (pullTotal_bijective γ.hom)).finrank_eq]
  refine finrank_two (H ℓ (Space Qb 1)) (a := 0) (b := 2 * 1) (by omega) (.ofBijective ((adicCupProduct _ (zero_add _)).flip g) ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩)
    (Duality.rank_one Leaves.hyper) fun i _ _ => ?_
  · refine Duality.cup_nondeg S (Push.isVariety_space 1).sp (zero_add _) x fun y => ?_
    obtain ⟨c, rfl⟩ := span y
    rw [map_smul, ← LinearMap.flip_apply, hx, smul_zero]
  · obtain ⟨c, rfl⟩ := span x
    exact ⟨c • one ℓ _, by rw [map_smul, LinearMap.flip_apply, S.one_cup]⟩
  · have := S.empty ∅ i
    refine (Push.pull_injective S (Scheme.emptyTo _) i fun n => ?_).subsingleton
    have := (Leaves.space (ZMod (ℓ ^ (n + 1))) ℓ (n + 1) Qb cast_ne 1).2.1 i (by rw [Int.odd_iff]; omega)
    exact Function.injective_of_subsingleton _

end MainClauses.ArithmeticGeometry.Chow.Tensor.Example
