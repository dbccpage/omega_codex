import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (puL)

namespace MainClauses.ArithmeticGeometry.Chow.Count

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z O S : Scheme.{0}} {d : ℕ}

theorem pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull f i (pull g i x) = pull (f ≫ g) i x :=
  (LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp f g i) x).symm

theorem pull_id (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x :=
  LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_id X i) x

theorem bijective_iso (e : X ≅ Y) (i : ℕ) : Function.Bijective (pull (ℓ := ℓ) e.hom i) :=
  Function.bijective_iff_has_inverse.2 ⟨pull e.inv i, fun x => by rw [pull_pull, e.inv_hom_id, pull_id], fun x => by rw [pull_pull, e.hom_inv_id, pull_id]⟩

theorem bijective_comp {f : X ⟶ Y} {g : Y ⟶ Z} {i : ℕ} (hf : Function.Bijective (pull (ℓ := ℓ) f i)) (hg : Function.Bijective (pull (ℓ := ℓ) g i)) :
    Function.Bijective (pull (ℓ := ℓ) (f ≫ g) i) := by
  have key : ⇑(pull (ℓ := ℓ) (f ≫ g) i) = pull f i ∘ pull g i := funext fun x => (pull_pull f g i x).symm
  rw [key]
  exact hf.comp hg

theorem pow_ne (m : ℕ) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

theorem bijective_int {f : X ⟶ Y} {i : ℕ} (h : ∀ n, Function.Bijective (puL (ZMod (ℓ ^ (n + 1))) f i)) : Function.Bijective (pullInt (ℓ := ℓ) f i) := by
  have lev : ∀ n, Function.Bijective (EtaleCohomologyTheory.ConstantSheafCohomology.pull f (EtaleCohomologyTheory.Zn ℓ n) i) := by
    rintro (_ | n)
    · exact ⟨fun a b _ => (EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero i).elim a b, fun a => ⟨0, (EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero i).elim _ _⟩⟩
    · refine ⟨fun a b e => (EtaleCohomologyTheory.levelCohomologyEquiv Y (n + 1) i).injective ((h n).1 ?_), fun a => ?_⟩
      · rw [← EtaleCohomologyTheory.levelCohomologyEquiv_pull, ← EtaleCohomologyTheory.levelCohomologyEquiv_pull, e]
      · obtain ⟨b, hb⟩ := (h n).2 (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i a)
        obtain ⟨b, rfl⟩ := (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) Y (n + 1) i).surjective b
        exact ⟨b, (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).injective (by rw [EtaleCohomologyTheory.levelCohomologyEquiv_pull, hb])⟩
  refine ⟨fun a b e => Subtype.ext (funext fun n => (lev n).1 ?_), fun y => ?_⟩
  · rw [← EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply, ← EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply]
    exact congrArg (fun z : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i => z.1 n) e
  · choose x hx using fun n => (lev n).2 (y.1 n)
    refine ⟨⟨x, fun n m e => (lev m).1 ?_⟩, Subtype.ext (funext fun n => (EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply f i n _).trans (hx n))⟩
    refine (EtaleCohomologyTheory.ConstantSheafCohomology.pull_map f (EtaleCohomologyTheory.Zn.r e) i (x n)).trans ?_
    rw [hx, hx]
    exact y.2 n m e

theorem isPure_iso {R : Type} [CommRing R] {z : Z ⟶ Sp R} (h : IsPure d z) (γ : X ⟶ Z) [IsIso γ] : IsPure d (γ ≫ z) := by
  obtain ⟨⟨n, e, _, he⟩, U, dense, smooth⟩ := h
  refine ⟨⟨n, γ ≫ e, inferInstance, by rw [Category.assoc, he]⟩, γ ⁻¹ᵁ U, dense.preimage γ.isOpenEmbedding.isOpenMap, ?_⟩
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have key : SmoothOfRelativeDimension (0 + d) (γ ∣_ U ≫ U.ι ≫ z) := inferInstance
  rwa [zero_add] at key

theorem isPure_variety {R : Type} [CommRing R] {z : Z ⟶ Sp R} (h : IsVariety d z) : IsPure d z := by
  have := h.1
  refine ⟨h.2, ⊤, dense_univ, ?_⟩
  have key : SmoothOfRelativeDimension (0 + d) ((⊤ : Z.Opens).ι ≫ z) := inferInstance
  rwa [zero_add] at key

variable (c : St_cup ℓ)
include c

theorem pull_congr {f g : X ⟶ Y} {i : ℕ} (h : ∀ n x, puL (ZMod (ℓ ^ (n + 1))) f i x = puL _ g i x) (v : H ℓ Y i) : pull f i v = pull g i v := by
  obtain ⟨m, x, hx⟩ := c.rat_surj v
  refine smul_right_injective _ (pow_ne (ℓ := ℓ) m) ?_
  change (ℓ : ℚ_[ℓ]) ^ m • pull f i v = (ℓ : ℚ_[ℓ]) ^ m • pull g i v
  rw [← map_smul, ← map_smul, hx, c.rat_pull, c.rat_pull]
  exact congrArg rat (c.ext _ _ fun n => by rw [c.level_pull, c.level_pull, h])

theorem bijective_rat {f : X ⟶ Y} {i : ℕ} (h : ∀ n, Function.Bijective (puL (ZMod (ℓ ^ (n + 1))) f i)) : Function.Bijective (pull (ℓ := ℓ) f i) := by
  have int := bijective_int h
  have zero : ∀ T : Scheme.{0}, rat (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ T i) = 0 := fun T => by
    have key := c.rat_add (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ T i) 0
    rw [add_zero] at key
    exact left_eq_add.1 key
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨m, x, hx⟩ := c.rat_surj v
    have one : rat (pullInt f i x) = rat 0 := by rw [← c.rat_pull, ← hx, map_smul, hv, smul_zero, zero]
    obtain ⟨k, hk⟩ := c.rat_eq _ _ one
    rw [smul_zero, ← map_smul] at hk
    have two := c.rat_smul ((ℓ : ℤ_[ℓ]) ^ k) x
    rw [(injective_iff_map_eq_zero _).1 int.1 _ hk, zero, ← hx, PadicInt.coe_pow, PadicInt.coe_natCast] at two
    exact (smul_eq_zero_iff_right (pow_ne m)).1 ((smul_eq_zero_iff_right (pow_ne k)).1 two.symm)
  · obtain ⟨m, x, hx⟩ := c.rat_surj v
    obtain ⟨x, rfl⟩ := int.2 x
    exact ⟨((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • rat x, by rw [map_smul, c.rat_pull, ← hx, inv_smul_smul₀ (pow_ne m)]⟩

theorem move (u : X ⟶ O) (s : S ⟶ O) (hu : ∀ i, Function.Bijective (pull (ℓ := ℓ) u i)) (hs : ∀ i, Function.Bijective (pull (ℓ := ℓ) s i))
    {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} {t' : H ℓ S (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (ht : ∀ y, t' (pull s _ y) = t (pull u _ y)) (D : Dual d t) :
    ∃ D' : Dual d t', ∀ {Z ZO ZS : Scheme.{0}} (u' : Z ⟶ ZO) (s' : ZS ⟶ ZO) (a b : Z ⟶ X) (a' b' : ZS ⟶ S) (A B : ZO ⟶ O), u' ≫ A = a ≫ u → u' ≫ B = b ≫ u →
      (∀ i (x : H ℓ O i), pull (s' ≫ A) i x = pull (a' ≫ s) i x) → s' ≫ B = b' ≫ s → ∃ y, pull u' _ y = D.diag a b ∧ pull s' _ y = D'.diag a' b' := by
  let U := fun i => LinearEquiv.ofBijective _ (hu i)
  let V := fun i => LinearEquiv.ofBijective _ (hs i)
  have back : ∀ i x, pull u i ((U i).symm x) = x := fun i x => (U i).apply_symm_apply x
  have basis : ∀ i p, (D.e i).map ((U i).symm.trans (V i)) p = pull s i ((U i).symm (D.e i p)) := fun i p => Module.Basis.map_apply _ _ _
  refine ⟨⟨D.r, fun i => (D.e i).map ((U i).symm.trans (V i)), fun i p => pull s _ ((U _).symm (D.e' i p)), fun i h p q => ?_⟩,
    fun u' s' a b a' b' A B ha hb ha' hb' => ⟨∑ i : Fin (2 * d + 1), (-1 : ℚ_[ℓ]) ^ i.1 • ∑ p, adicCupProduct _ (Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2))
      (pull A i ((U i).symm (D.e i p))) (pull B _ ((U _).symm (D.e' i p))), ?_, ?_⟩⟩
  · rw [basis, ← c.pull_cup, ht, c.pull_cup, back, back, D.dual i h]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [c.pull_cup, pull_pull, pull_pull, ha, hb, ← pull_pull, ← pull_pull, back, back]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [c.pull_cup, pull_pull, pull_pull, ha', hb', ← pull_pull, ← pull_pull, ← basis]

theorem assemble {ZO ZS P P' : Scheme.{0}} {u : X ⟶ O} {s : S ⟶ O} (hu : ∀ i, Function.Bijective (pull (ℓ := ℓ) u i)) (hs : ∀ i, Function.Bijective (pull (ℓ := ℓ) s i))
    {θ : H ℓ P (2 * d) →ₗ[ℚ_[ℓ]] H ℓ P' (2 * d)} (hθ : Function.Bijective θ) {u' : Z ⟶ ZO} {s' : ZS ⟶ ZO} {a b : Z ⟶ X} {a' b' : ZS ⟶ S} {A B : ZO ⟶ O}
    (ha : u' ≫ A = a ≫ u) (hb : u' ≫ B = b ≫ u) (ha' : s' ≫ A = a' ≫ s) (hb' : s' ≫ B = b' ≫ s) {γ : X ⟶ X} {Φ : O ⟶ O} {F : S ⟶ S} (hγ : u ≫ Φ = γ ≫ u)
    (hF : ∀ i (x : H ℓ O i), pull (s ≫ Φ) i x = pull (F ≫ s) i x) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] H ℓ P (2 * d)} {τ : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ P (2 * d)}
    {t' : H ℓ S (2 * d) →ₗ[ℚ_[ℓ]] H ℓ P' (2 * d)} {τ' : H ℓ ZS (2 * d) →ₗ[ℚ_[ℓ]] H ℓ P' (2 * d)} (ht : ∀ y, θ (t (pull u _ y)) = t' (pull s _ y))
    (hτ : ∀ y, θ (τ (pull u' _ y)) = τ' (pull s' _ y)) {N : ℚ_[ℓ]}
    (hN : ∀ (ω : H ℓ P' (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ t')), ω (τ' (D.diag (a' ≫ F) b')) = N)
    {ω : H ℓ P (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d (ω ∘ₗ t)) : ω (τ (D.diag (a ≫ γ) b)) = N := by
  obtain ⟨ω', hω'⟩ : ∃ ω' : H ℓ P' (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ x, ω' (θ x) = ω x :=
    ⟨ω ∘ₗ (LinearEquiv.ofBijective θ hθ).symm.toLinearMap, fun x => congrArg ω ((LinearEquiv.ofBijective θ hθ).symm_apply_apply x)⟩
  obtain ⟨D', hD'⟩ := move c u s hu hs (t' := ω' ∘ₗ t') (fun y => by rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ht, hω']) D
  obtain ⟨y, hy, hy'⟩ := hD' u' s' (a ≫ γ) b (a' ≫ F) b' (A ≫ Φ) B (by rw [← Category.assoc, ha, Category.assoc, hγ, Category.assoc]) hb
    (fun i x => by rw [← Category.assoc, ha', Category.assoc, ← pull_pull, hF, pull_pull, Category.assoc]) hb'
  rw [← hN ω' D', ← hy', ← hτ, hω', hy]

end MainClauses.ArithmeticGeometry.Chow.Count
