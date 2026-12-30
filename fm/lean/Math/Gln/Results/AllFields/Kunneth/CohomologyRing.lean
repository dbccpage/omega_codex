import Gln.Results.AllFields.TensorMotives.Defs
import Gln.Results.AllFields.Kunneth.PerfectPairings
import Gln.Results.AllFields.ProperCorrespondences.TraceMap
import Gln.Results.AllFields.ProperCorrespondences.PoincareDuality
import Gln.Results.AllFields.ProperCorrespondences.InverseAndDirectImages

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Tot

open Category (pullTotal_lof)
open ProperChow.Calculus (ind)

section

open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology

variable {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {W X Y : Scheme.{0}} {w : W ⟶ Sp R} {f : X ⟶ Sp R} {g : Y ⟶ Sp R} {a : W ⟶ X} {b : W ⟶ Y}

theorem isPullback_baseChangeMap₄ (P : IsPullback a b f g) (ha : a ≫ f = w) (hb : b ≫ g = w) : IsPullback (bcMap φ a ha) (bcMap φ b hb) (pullback.snd f (spectrumMap₂ φ)) (pullback.snd g (spectrumMap₂ φ)) := by
  refine .of_right ?_ ((bcMap_snd a ha).trans (bcMap_snd b hb).symm) (.of_hasPullback f (spectrumMap₂ φ))
  rw [bcMap_fst, ← pullback.condition]
  exact (bcMap_isPullback b hb).paste_horiz P

end

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct Chow.one pullTotal integral push ProperChow.integral ProperChow.form

variable {ℓ : ℕ} [Fact ℓ.Prime] {d e : ℕ} {X Y Z : Scheme.{0}}

theorem cup_lof {i j k : ℕ} (s : i + j = k) (x : H ℓ X i) (y : H ℓ X j) :
    cupTotal ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j y) = lof ℚ_[ℓ] ℕ (H ℓ X) k (adicCupProduct k s x y) := by
  subst s
  rw [cupTotal, toModule_lof, LinearMap.flip_apply, toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

theorem totalPushPull_lof {κ : Type} [Field κ] (h : Hyper ℓ κ) (y : Y ⟶ Spec (.of κ)) (a : Z ⟶ X) (b : Z ⟶ Y) {i i' : ℕ} (s : i + 2 * d = i' + 2 * e) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) i' (push h e d y b i i' (pull a i x)) := by
  obtain rfl : i' = i + 2 * d - 2 * e := by omega
  rw [totalPushPull, toModule_lof, ite_eq_left (by omega), LinearMap.comp_apply, LinearMap.comp_apply]

theorem totalPushPull_lof_eq_zero {κ : Type} [Field κ] (h : Hyper ℓ κ) (y : Y ⟶ Spec (.of κ)) (a : Z ⟶ X) (b : Z ⟶ Y) {i : ℕ} (s : ¬2 * e ≤ i + 2 * d) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = 0 := by
  rw [totalPushPull, toModule_lof, ite_eq_right s, LinearMap.zero_apply]

attribute [local irreducible] cupTotal totalPushPull

theorem assoc (x y z : Total ℓ X) : cupTotal ℓ X (cupTotal ℓ X x y) z = cupTotal ℓ X x (cupTotal ℓ X y z) := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
  refine ind (F := ℚ_[ℓ]) y (fun j y => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  refine ind (F := ℚ_[ℓ]) z (fun k z => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]
  rw [cup_lof rfl, cup_lof rfl, cup_lof rfl, cup_lof (add_assoc i j k).symm, (st_cup ℓ).assoc rfl rfl]

theorem comm {i j : ℕ} (x : H ℓ X i) (y : H ℓ X j) : cupTotal ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j y) =
    (-1 : ℚ_[ℓ]) ^ (i * j) • cupTotal ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) j y) (lof ℚ_[ℓ] ℕ (H ℓ X) i x) := by
  rw [cup_lof rfl, cup_lof (add_comm j i), (st_cup ℓ).comm rfl (add_comm j i), map_smul]

theorem one_cup (x : Total ℓ X) : cupTotal ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) 0 (one ℓ X)) x = x := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, ha, hb]
  rw [cup_lof (zero_add i), (st_cup ℓ).one_cup]

theorem cup_one (x : Total ℓ X) : cupTotal ℓ X x (lof ℚ_[ℓ] ℕ (H ℓ X) 0 (one ℓ X)) = x := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, LinearMap.add_apply, ha, hb]
  rw [comm, one_cup, mul_zero, pow_zero, one_smul]

theorem pull_cup (a : Y ⟶ X) (x y : Total ℓ X) : pullTotal ℓ a (cupTotal ℓ X x y) = cupTotal ℓ Y (pullTotal ℓ a x) (pullTotal ℓ a y) := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, ha, hb]
  refine ind (F := ℚ_[ℓ]) y (fun j y => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb]
  rw [cup_lof rfl, pullTotal_lof, pullTotal_lof, pullTotal_lof, cup_lof rfl, (st_cup ℓ).pull_cup]

theorem pull_one (a : Y ⟶ X) : pullTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) 0 (one ℓ X)) = lof ℚ_[ℓ] ℕ (H ℓ Y) 0 (one ℓ Y) := by
  rw [pullTotal_lof, (st_cup ℓ).pull_one]

variable (h : Hyper ℓ Qb)

variable (d) in
def int (f : X ⟶ Spec (.of Qb)) : Total ℓ X →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := integral h d f ∘ₗ DirectSum.component ℚ_[ℓ] ℕ (H ℓ X) (2 * d)

theorem int_lof (f : X ⟶ Spec (.of Qb)) (x : H ℓ X (2 * d)) : int d h f (lof ℚ_[ℓ] ℕ (H ℓ X) _ x) = integral h d f x := by
  rw [int, LinearMap.comp_apply, DirectSum.component.lof_self]

theorem int_neg (f : X ⟶ Spec (.of Qb)) {i : ℕ} (s : i ≠ 2 * d) (x : H ℓ X i) : int d h f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = 0 := by
  rw [int, LinearMap.comp_apply, DirectSum.component.of, dite_eq_right s, map_zero]

attribute [local irreducible] int

theorem calculus : ProperChow.InverseDirectImageCalculus h := open ProperChow in ProperChow.calculus geo (traceMap geo) (perfect geo (traceMap geo)) ℓ h

theorem form_eq {f : X ⟶ Spec (.of Qb)} (hf : IsPure d f) (x y : Total ℓ X) : ProperChow.form h d f x y = int d h f (cupTotal ℓ X x y) := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  refine ind (F := ℚ_[ℓ]) y (fun j y => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]
  by_cases s : i + j = 2 * d
  · rw [ProperChow.Calculus.form_pos h f s, cup_lof s, int_lof, ((calculus h).chow d f hf).2]
  · rw [ProperChow.Calculus.form_neg h f s, cup_lof rfl, int_neg h f s]

variable {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} (hy : IsVariety d y)
include hy

theorem perfect : (∀ x, (∀ w, int d h y (cupTotal ℓ Y x w) = 0) → x = 0) ∧ ∀ x, (∀ w, int d h y (cupTotal ℓ Y w x) = 0) → x = 0 :=
  have p := ((calculus h).perfect ⟨hy.1, hy.isProper⟩).2
  ⟨fun x hx => p.1 x fun w => (form_eq h (Duality.isPure hy) x w).trans (hx w), fun x hx => p.2 x fun w => (form_eq h (Duality.isPure hy) w x).trans (hx w)⟩

theorem adjoint (hz : IsPure e z) (a : Z ⟶ X) {b : Z ⟶ Y} (hb : b ≫ y = z) (x : Total ℓ X) (w : Total ℓ Y) :
    int d h y (cupTotal ℓ Y (totalPushPull h e d y a b x) w) = int e h z (cupTotal ℓ Z (pullTotal ℓ a x) (pullTotal ℓ b w)) ∧
    int d h y (cupTotal ℓ Y w (totalPushPull h e d y a b x)) = int e h z (cupTotal ℓ Z (pullTotal ℓ b w) (pullTotal ℓ a x)) := by
  subst hb
  rw [(calculus h).roof a b hy hz, LinearMap.comp_apply, ← form_eq h (Duality.isPure hy), ← form_eq h (Duality.isPure hy), ← form_eq h hz, ← form_eq h hz]
  exact (calculus h).adjoint e b ⟨hy.1, hy.isProper⟩ _ _

end MainClauses.ArithmeticGeometry.Chow.Tensor.Tot
