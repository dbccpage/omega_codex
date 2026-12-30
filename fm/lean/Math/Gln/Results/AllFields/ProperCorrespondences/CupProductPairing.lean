import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProperBaseChange
import Gln.Results.Clauses.Motives.ChowCorrespondences.KeyFormula
import Gln.Results.Clauses.Motives.ChowCohomology.CupProduct

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open EtaleCohomologyTheory (EtaleHypercohomology done DerivedArrowOver IntegralAdicCohomology)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow.Levels

open Chow (H adicCupProduct cupInt)
open Chow.Key (common rt levelReductionSemilinear exists_rt_eq_smul rt_cupInt_eq_cup map_padicInt_smul₂ lv_cupInt_eq_comp exists_ne_zero_forall_lv_lift pow_ne top)
open Proper (IsSmoothProper)

theorem eq_zero {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {e i j : ℤ} {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : EtaleCohomologyTheory.Perfect t) (h : i + j = e) (v : EtaleHypercohomology (done Λ X) i)
    (hv : ∀ w : EtaleHypercohomology (done Λ X) j, t (v.comp w (𝟙 X) e (Category.id_comp _) h) = 0) : v = 0 := by
  refine (ht (done Λ X) 0 0 j i h).1 (LinearMap.ext fun w => ?_)
  change t (DerivedArrowOver.act _ _ _) = t (DerivedArrowOver.act _ _ _)
  rw [DerivedArrowOver.act_id_map _ _ h, DerivedArrowOver.act_id_map _ _ h, DerivedArrowOver.zero_comp, map_zero]
  exact hv w

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} (hf : IsSmoothProper d f)

include hf

theorem good (n : ℕ) : EtaleCohomologyTheory.Good (ZMod (ℓ ^ (n + 1))) d f := by
  have := hf.2
  exact ⟨hf.1, hf.2, Proper.pbc (n := ℓ ^ (n + 1)) (by rw [Nat.cast_pow]; exact (EtaleCohomologyTheory.natCast_Qb_ne_zero (l := ℓ)).isUnit.pow _) f⟩

theorem allFin : EtaleCohomologyTheory.AllFin ℓ X := by
  rintro (_ | m) i
  · have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
    infer_instance
  · have := (good (ℓ := ℓ) hf m).finite EtaleCohomologyTheory.natCast_Qb_ne_zero i
    exact Finite.of_equiv _ (EtaleCohomologyTheory.levelCohomologyEquiv X (m + 1) i).toEquiv.symm

theorem finite (i : ℕ) : Module.Finite ℚ_[ℓ] (H ℓ X i) := by
  have := (allFin (ℓ := ℓ) hf).fg i
  exact EtaleCohomologyTheory.padicBaseChangeObj_finite (M := IntegralAdicCohomology ℓ X i)

theorem subsingleton (i : ℕ) (hi : 2 * d < i) : Subsingleton (H ℓ X i) := by
  have : Subsingleton (IntegralAdicCohomology ℓ X i) :=
    ⟨fun x y => (Chow.st_cup ℓ).ext x y fun n => ((good (ℓ := ℓ) hf n).cd EtaleCohomologyTheory.natCast_Qb_ne_zero (EtaleCohomologyTheory.one _ X) (i : ℤ) (by omega)).elim _ _⟩
  exact EtaleCohomologyTheory.padicBaseChangeObj_subsingleton (M := IntegralAdicCohomology ℓ X i)

attribute [local irreducible] EtaleCohomologyTheory.W

theorem cup_nondeg {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ X i) (hx : ∀ y, adicCupProduct _ h x y = 0) : x = 0 := by
  have C := Chow.st_cup ℓ
  have F := allFin (ℓ := ℓ) hf
  have h' : j + i = 2 * d := by omega
  obtain ⟨c, c0, x₀, e⟩ := exists_rt_eq_smul C x
  have := F.fg j
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := IntegralAdicCohomology ℓ X j)
  obtain ⟨c', c0', hc⟩ := common (ℓ := ℓ) (fun k a => cupInt _ h' (s k) (a • x₀) = 0)
    (fun k a a' e => by rw [mul_smul, map_smul, e, smul_zero]) fun k => by
      obtain ⟨m, hm⟩ := C.rat_eq (cupInt _ h' (s k) x₀) 0
        (show rt C _ = rt C _ by rw [rt_cupInt_eq_cup, e, map_smul, C.comm h' h, hx, smul_zero, smul_zero, map_zero])
      exact ⟨_, pow_ne m, by rw [map_smul, hm, smul_zero]⟩
  have all (y) : cupInt _ h' y (c' • x₀) = 0 :=
    LinearMap.congr_fun (LinearMap.ext_on_range (f := (cupInt _ h').flip (c' • x₀)) (g := 0) hs hc) y
  obtain ⟨N, N0, hN⟩ := exists_ne_zero_forall_lv_lift (i := j) C F j rfl
  have zero : N • c' • x₀ = 0 := C.ext _ _ fun n => by
    obtain ⟨t, ht⟩ := EtaleCohomologyTheory.fin_perfect EtaleCohomologyTheory.natCast_Qb_ne_zero (good (ℓ := ℓ) hf n)
    refine (eq_zero (j := j) ht (by omega) (levelReductionSemilinear C n i rfl (N • c' • x₀)) fun w => ?_).trans (map_zero (levelReductionSemilinear C n i rfl)).symm
    obtain ⟨y, hy⟩ := hN n w
    have k := lv_cupInt_eq_comp C h' n j i (2 * d) rfl rfl (top d) y (c' • x₀)
    rw [all, map_zero, hy, DerivedArrowOver.comp_smul] at k
    rw [map_smulₛₗ, DerivedArrowOver.smul_comp, ← k, map_zero]
  have k := congrArg (rt C) zero
  rw [map_padicInt_smul₂, map_padicInt_smul₂, e, map_zero, smul_smul, smul_smul] at k
  exact (smul_eq_zero.1 k).resolve_left (mul_ne_zero (mul_ne_zero (PadicInt.coe_ne_zero.2 N0) (PadicInt.coe_ne_zero.2 c0')) (PadicInt.coe_ne_zero.2 c0))

end MainClauses.ArithmeticGeometry.ProperChow.Levels
