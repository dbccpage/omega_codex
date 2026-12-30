import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.Kunneth.CohomologyRing

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum
open EtaleCohomologyTheory (EtaleHypercohomology done DerivedArrowOver IntegralAdicCohomology AllFin)
open PadicInt (toZModPow)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

namespace Span

open Key ProperChow.Levels
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct

variable {d e : ℕ} {W X Y : Scheme.{0}} {a : W ⟶ X} {b : W ⟶ Y}

theorem smooth {K : Type} [Field K] {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)} (sq : IsPullback a b f g) (hf : IsSmoothProper d f) (hg : IsSmoothProper e g) :
    IsSmoothProper (d + e) (a ≫ f) := by
  have := hg.1
  have := hg.2
  have : SmoothOfRelativeDimension d b := (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback sq hf.1
  have : IsProper b := MorphismProperty.of_isPullback (P := @IsProper) sq hf.2
  rw [sq.w]
  exact ⟨inferInstance, inferInstance⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] (C : St_cup ℓ) {f : X ⟶ Spec (.of Qb)} {g : Y ⟶ Spec (.of Qb)}

theorem families (hf : IsSmoothProper d f) (D : ℕ) : ∃ (r : ℕ → ℕ) (x : ∀ i, Fin (r i) → IntegralAdicCohomology ℓ X i) (s : ℤ_[ℓ]), s ≠ 0 ∧ ∀ i ≤ D, ∀ n,
    (∀ y : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (i : ℕ), (toZModPow (p := ℓ) (n + 1) s : ZMod (ℓ ^ (n + 1))) • y ∈ Submodule.span (ZMod (ℓ ^ (n + 1))) (Set.range fun p => levelReductionSemilinear C n i rfl (x i p))) ∧
    ∀ c : Fin (r i) → ZMod (ℓ ^ (n + 1)), ∑ p, c p • levelReductionSemilinear C n i rfl (x i p) = 0 → ∀ p, toZModPow (p := ℓ) (n + 1) s * c p = 0 := by
  have := finite (ℓ := ℓ) hf
  let B (i) := Module.finBasis ℚ_[ℓ] (H ℓ X i)
  obtain ⟨u, u0, x, hx⟩ := family C D _ (fun i => i) fun i => B i
  obtain ⟨s, s0, hs⟩ := common (ℓ := ℓ) (I := Fin (D + 1))
    (fun i c => ∀ n (y : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (i : ℕ)), (toZModPow (p := ℓ) (n + 1) c : ZMod (ℓ ^ (n + 1))) • y ∈ Submodule.span (ZMod (ℓ ^ (n + 1))) (Set.range fun p => levelReductionSemilinear C n (i : ℕ) rfl (x i p)))
    (fun i c c' h n y => by rw [map_mul, mul_smul]; exact Submodule.smul_mem _ _ (h n y))
    fun i => generate C (allFin hf) (B i) (x i) u (PadicInt.coe_ne_zero.2 u0) (hx i (Nat.le_of_lt_succ i.2))
  obtain ⟨s', s0', hs'⟩ := common (ℓ := ℓ) (I := Σ i : Fin (D + 1), Fin (Module.finrank ℚ_[ℓ] (H ℓ X i)))
    (fun q s => ∀ n (c : _ → ZMod (ℓ ^ (n + 1))), ∑ p, c p • levelReductionSemilinear C n (q.1 : ℕ) rfl (x q.1 p) = 0 → toZModPow (p := ℓ) (n + 1) s * c q.2 = 0)
    (fun q s s' h n c hc => by rw [map_mul, mul_assoc, h n c hc, mul_zero]) fun ⟨i, q⟩ => by
      obtain ⟨σ, σ0, hσ⟩ := descend C (allFin hf) ((B i).coord q) (i : ℕ) rfl
      refine ⟨σ * u, mul_ne_zero σ0 u0, fun n c hc => ?_⟩
      obtain ⟨t, ht⟩ := hσ n
      have k := congrArg t hc
      have value (p) : (B i).coord q (rt C (x i p)) = u * Finsupp.single p 1 q := by
        rw [hx _ (Nat.le_of_lt_succ i.2), map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      rw [map_sum, map_zero, Finset.sum_eq_single q (fun p _ h => by
          rw [map_smul, ht _ 0 (by rw [value, Finsupp.single_eq_of_ne' h, mul_zero, PadicInt.coe_zero]), mul_zero, map_zero, smul_zero]) (fun h => (h (Finset.mem_univ q)).elim),
        map_smul, ht _ u (by rw [value, Finsupp.single_eq_same, mul_one])] at k
      exact (mul_comm _ _).trans k
  refine ⟨_, x, s' * s, mul_ne_zero s0' s0, fun i h n => ⟨fun y => ?_, fun c hc p => ?_⟩⟩
  · rw [map_mul, mul_smul]
    exact Submodule.smul_mem _ _ (hs ⟨i, Nat.lt_succ_of_le h⟩ n y)
  · rw [map_mul, mul_right_comm, hs' ⟨⟨i, Nat.lt_succ_of_le h⟩, p⟩ n c hc, zero_mul]

theorem functional (sq : IsPullback a b f g) (hf : IsSmoothProper d f) (hg : IsSmoothProper e g) {m : ℕ} (t : H ℓ W m →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (ht : ∀ i j (h : i + j = m) x y, t (adicCupProduct m h (pull a i x) (pull b j y)) = 0) (z : H ℓ W m) : t z = 0 := by
  have C := st_cup ℓ
  have := hf.2
  have := hg.2
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated X := .of_hom f
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated Y := .of_hom g
  obtain ⟨r, y, s, s0, hy⟩ := families C hg (2 * e)
  obtain ⟨N, N0, hN⟩ := common (ℓ := ℓ) (I := Fin (m + 1))
    (fun i N => ∀ n x, ∃ x' : IntegralAdicCohomology ℓ X i, levelReductionSemilinear C n (i : ℕ) rfl x' = (toZModPow (p := ℓ) (n + 1) N : ZMod (ℓ ^ (n + 1))) • x)
    (fun i c c' h n x => (h n x).elim fun x' k => ⟨c' • x', by rw [map_smulₛₗ, k, map_mul, mul_smul]⟩) fun i => exists_ne_zero_forall_lv_lift C (allFin hf) _ rfl
  obtain ⟨σ, σ0, hσ⟩ := descend C (allFin (smooth sq hf hg)) t m rfl
  by_contra z0
  obtain ⟨c, c0, z', hz⟩ := exists_rt_eq_smul C ((t z)⁻¹ • z)
  refine mul_ne_zero N0 (mul_ne_zero (pow_ne_zero (2 * (2 * e + 1)) s0) (mul_ne_zero σ0 c0)) (PadicInt.ext_of_toZModPow.1 ?_)
  rintro (_ | n)
  · exact (ZMod.subsingleton_iff.2 (pow_zero ℓ)).elim _ _
  obtain ⟨t', ht'⟩ := hσ n
  have k := (Submodule.span_le (p := LinearMap.ker ((toZModPow (p := ℓ) (n + 1) N : ZMod (ℓ ^ (n + 1))) • t'))).2 ?_
    (EtaleCohomologyTheory.kunneth_mem_span_box (good hg n).pbc sq.flip (2 * e) (fun j h => (good hg n).cd EtaleCohomologyTheory.natCast_Qb_ne_zero (EtaleCohomologyTheory.one _ Y) j (by omega)) (fun j => Fin (r j))
      (fun j p => levelReductionSemilinear C n j rfl (y j p)) _ (fun j h => (hy j h n).1) (fun j h => (hy j h n).2) m (levelReductionSemilinear C n m rfl z'))
  · rw [LinearMap.mem_ker, LinearMap.smul_apply, map_smul, ht' z' c (by rw [hz, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ z0, mul_one])] at k
    rw [map_mul, map_mul, map_pow, map_zero]
    exact k
  rintro _ ⟨j, -, p, i, h, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply, ← map_smul, EtaleCohomologyTheory.box, ← DerivedArrowOver.comp_smul, ← map_smul]
  rcases lt_or_ge i 0 with neg | pos
  · rw [(EtaleCohomologyTheory.subsingleton_HH_single_of_neg (EtaleCohomologyTheory.one _ X) i neg).elim (_ • x) 0, map_zero, DerivedArrowOver.comp_zero, map_zero]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le pos
  obtain ⟨x', hx⟩ := hN ⟨i, by omega⟩ n x
  rw [← hx, ← lv_pullInt_eq, ← lv_pullInt_eq, ← lv_cupInt_eq_comp C (show i + j = m by omega) n _ _ _ rfl rfl rfl, ht' _ 0 (by rw [rt_cupInt_eq_cup, rt_pullInt_eq_pull, rt_pullInt_eq_pull, ht, PadicInt.coe_zero]), mul_zero, map_zero]

end Span

theorem span : St_span := fun ℓ _ d e W X Y f g a b sq hf hg => by
  refine LinearMap.range_eq_top.1 (Submodule.dualAnnihilator_eq_bot_iff.1 (eq_bot_iff.2 fun t ht => ?_))
  refine linearMap_ext _ fun m => LinearMap.ext (Span.functional sq hf hg _ fun i j h x y => ?_)
  refine (Submodule.mem_dualAnnihilator t).1 ht _ ⟨lof ℚ_[ℓ] ℕ (H ℓ X) i x ⊗ₜ lof ℚ_[ℓ] ℕ (H ℓ Y) j y, ?_⟩
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, Category.pullTotal_lof, Category.pullTotal_lof, Tot.cup_lof h]

end MainClauses.ArithmeticGeometry.Chow.Tensor
