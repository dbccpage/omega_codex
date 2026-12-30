import Gln.GaussianModel.Ramanujan.Labels.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

namespace RamanujanBound.Labels
open MeasureTheory Function Filter

namespace Digits
variable {Γ : Type} {K R n : Type*} [Group Γ] [Fintype n] [DecidableEq n]

theorem exists_lift [CommRing R] [CommRing K] (e : R →+* K) (inj : Injective e) (f : Γ →* Matrix n n K) {S : Set Γ} (gen : Submonoid.closure S = ⊤)
    (h : ∀ γ ∈ S, ∀ i j, ∃ r, e r = f γ i j) : ∃ g : Γ →* Matrix n n R, ∀ γ, e.mapMatrix (g γ) = f γ := by
  have ex (γ) : ∃ x, e.mapMatrix x = f γ := by
    induction gen.ge (Submonoid.mem_top γ) using Submonoid.closure_induction with
    | mem γ m => choose r k using h γ m; exact ⟨.of r, Matrix.ext k⟩
    | one => exact ⟨1, by simp only [map_one]⟩
    | mul _ _ _ _ a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x * y, by simp only [map_mul, a, b]⟩
  choose g k using ex
  have inj : Injective (e.mapMatrix (m := n)) := Matrix.map_injective inj
  exact ⟨⟨⟨g, inj (by simp only [k, map_one])⟩, fun _ _ => inj (by simp only [k, map_mul])⟩, k⟩

theorem exists_rational [Group.FG Γ] [Field K] [CharZero K] (f : Γ →* Matrix n n K) (alg : ∀ γ i j, IsAlgebraic ℚ (f γ i j)) :
    ∃ (m : ℕ) (ρ : Γ →* Matrix (Fin m) (Fin m) ℚ), ∀ γ, ρ γ = 1 → f γ = 1 := by
  obtain ⟨S, gen, fin⟩ := Monoid.fg_iff.1 (inferInstance : Monoid.FG Γ)
  have := fin.to_subtype
  obtain ⟨E, _, mem⟩ : ∃ E : Subalgebra ℚ K, Module.Finite ℚ E ∧ ∀ γ ∈ S, ∀ i j, f γ i j ∈ E :=
    ⟨Algebra.adjoin ℚ (.range fun x : S × n × n => f x.1 x.2.1 x.2.2),
      Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (Set.forall_mem_range.2 fun _ => (alg ..).isIntegral),
      fun γ m i j => Algebra.subset_adjoin ⟨(⟨γ, m⟩, i, j), rfl⟩⟩
  obtain ⟨g, h⟩ := exists_lift (algebraMap E K) Subtype.val_injective f gen fun γ m i j => ⟨⟨_, mem γ m i j⟩, rfl⟩
  let b := Module.finBasis ℚ (Matrix n n E)
  exact ⟨_, (Algebra.leftMulMatrix b).toMonoidHom.comp g, fun γ e => by
    rw [← h, Algebra.leftMulMatrix_injective b (a₁ := g γ) (e.trans (map_one _).symm), map_one]⟩

theorem exists_eigen {H : Type} [Group H] (h : H) {θ : ℂ} (unit : ‖θ‖ = 1) {ε : ℝ} (large : 2 * Real.pi ≤ ε * orderOf h) :
    ∃ g : H → ℂ, ∀ x, ‖g x‖ = 1 ∧ ‖g (h * x) - θ * g x‖ ≤ ε := by
  have ne : (orderOf h : ℝ) ≠ 0 := fun e => by rw [e] at large; linarith [Real.pi_pos]
  have pos : 0 < 2 * Real.pi / orderOf h := by positivity
  obtain ⟨k, ⟨lo, hi⟩, -⟩ := existsUnique_zsmul_near_of_pos' pos θ.arg
  obtain ⟨ζ, one, near⟩ : ∃ ζ : Circle, ζ ^ orderOf h = 1 ∧ ‖θ - ζ‖ ≤ ε := by
    refine ⟨.exp (k • (2 * Real.pi / orderOf h)), ?_, ?_⟩
    · rw [← Circle.exp_nsmul, Circle.exp_eq_one]; exact ⟨k, by simp; field_simp⟩
    generalize k • (2 * Real.pi / orderOf h) = t at *
    have : θ - Circle.exp t = Circle.exp t * (Complex.exp (.I * (θ.arg - t : ℝ)) - 1) := by
      nth_rw 1 [← θ.norm_mul_exp_arg_mul_I]; simp [unit, mul_sub, ← Complex.exp_add, mul_comm]
    rw [this, norm_mul, Circle.norm_coe, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_of_nonneg lo]; exact hi.le.trans ((div_le_iff₀ (by positivity)).2 large))
  let r (x : H) := (Quotient.mk (QuotientGroup.rightRel (.zpowers h)) x).out
  have same (x) : r (h * x) = r x := congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp)))
  have ex (x) : ∃ k : ℤ, h ^ k = x * (r x)⁻¹ := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (.zpowers h)) x)
  choose k e using ex
  refine ⟨fun x => (ζ ^ k x : Circle), fun x => ⟨Circle.norm_coe _, ?_⟩⟩
  have : ζ ^ k (h * x) = ζ ^ (1 + k x) := zpow_eq_zpow_iff_modEq.2 <| .of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one one)) <|
    zpow_eq_zpow_iff_modEq.1 (by rw [zpow_one_add, e, e, same, mul_assoc])
  dsimp only
  rwa [this, zpow_one_add, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one, norm_sub_rev]

theorem isLocallyConstant_mod (p k : ℕ) [Fact p.Prime] : IsLocallyConstant (PadicInt.toZModPow (p := p) k) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 p.pos_of_neZero) (-k))] with y h
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

end Digits

open Digits in
theorem exists_tuning {Γ : Type} {K n : Type*} [Group Γ] [Group.FG Γ] [Field K] [CharZero K] [Fintype n] [DecidableEq n] (f : Γ →* GL n K)
    (alg : ∀ γ i j, IsAlgebraic ℚ (f γ i j)) {γ : Γ} (inf : ¬IsOfFinOrder (f γ)) :
    ∃ (Ω : Type) (_ : MulAction Γ Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsAdelic Γ Ω ∧ IsProbabilityMeasure μ ∧ SMulInvariantMeasure Γ Ω μ ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ ε > 0, ∃ g : SimpleFunc Ω ℂ, ∀ ω, ‖g ω‖ = 1 ∧ ‖g (γ • ω) - θ * g ω‖ ≤ ε := by
  obtain ⟨m, ρ, ker⟩ := exists_rational ((Units.coeHom _).comp f) alg
  obtain ⟨S, gen, fin⟩ := Monoid.fg_iff.1 (inferInstance : Monoid.FG Γ)
  obtain ⟨p, hp, large⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (fin.eventually_all.2 fun γ _ =>
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_gt_atTop (ρ γ i j).den)).exists
  have := Fact.mk hp
  obtain ⟨σ, lift⟩ := exists_lift (PadicInt.Coe.ringHom (p := p)) Subtype.val_injective ((Rat.castHom _).mapMatrix.toMonoidHom.comp ρ) gen
    fun γ h i j => ⟨⟨ρ γ i j, Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt (Rat.pos _) (large γ h i j))⟩, rfl⟩
  replace lift (γ i j) : (σ γ i j : ℚ_[p]) = ρ γ i j := congrFun₂ (lift γ) i j
  let Ω := GL (Fin m) ℤ_[p]
  let act : MulAction Γ Ω := .compHom Ω σ.toHomUnits
  let ms : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  have : CompactSpace (Matrix (Fin m) (Fin m) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin m → Fin m → ℤ_[p]))
  have cont (i j) : Continuous fun x : Ω => x i j := Units.continuous_val.matrix_elem i j
  let u (x : Ω) (i : Fin m × Fin m) : ℚ_[p] := x i.1 i.2
  have inj : Injective u := fun x y h => Units.ext (Matrix.ext fun i j => Subtype.ext (congrFun h (i, j)))
  have cu (i) : Continuous (u · i) := continuous_subtype_val.comp (cont ..)
  have := ((continuous_pi cu).isClosedEmbedding inj).polishSpace
  have : MeasurableConstSMul Γ Ω := ⟨fun γ => measurable_const_mul (σ.toHomUnits γ)⟩
  refine ⟨Ω, act, ms, .haarMeasure ⊤, ⟨?_⟩, ⟨Measure.haarMeasure_self⟩, ⟨fun γ s _ => measure_preimage_mul _ (σ.toHomUnits γ) s⟩, fun θ unit ε pos => ?_⟩
  · let none (F : Type) [NormedField F] : Coords (fun (γ : Γ) (_ : Ω) => γ) F := ⟨Empty, 1, 0, nofun, nofun⟩
    have ex (ℓ : ℕ) [Fact ℓ.Prime] : ∃ c : Coords (fun (γ : Γ) (_ : Ω) => γ) ℚ_[ℓ], (ℓ ≠ p → IsEmpty c.ι) ∧ (ℓ = p → Injective c.u) := by
      obtain rfl | ne := eq_or_ne p ℓ
      · refine ⟨⟨_, (Matrix.blockDiagonalRingHom _ (Fin m) ℚ).toMonoidHom.comp (.pi fun _ => ρ), u, fun i => (cu i).borel_measurable, fun γ x i => ?_⟩,
          by simp, fun _ => inj⟩
        change (((σ γ * x.1) i.1 i.2 : ℤ_[p]) : ℚ_[p]) = _
        simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Rat.cast (K := ℚ_[p])), u, lift, PadicInt.coe_sum]
      · exact ⟨none _, fun _ => Empty.instIsEmpty, fun h => (ne h.symm).elim⟩
    choose c empty sep using ex
    have := fin.to_subtype
    have : Countable (FreeMonoid S) := inferInstanceAs (Countable (List S))
    have := (MonoidHom.mrange_eq_top.1 ((Submonoid.closure_eq_mrange S).symm.trans gen)).countable
    exact ⟨{
      G := Γ, a γ _ := γ, measurable _ _ := .const _, cocycle _ _ _ := rfl, real := none ℝ, adic := @c
      integral _ := ⟨p + 1, fun ℓ _ l i => (empty ℓ (by omega)).elim i⟩ }, fun _ _ _ h => sep p rfl (h p)⟩
  let q (k) : Ω →* GL (Fin m) (ZMod (p ^ k)) := Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k)
  have ne (d) (h : 0 < d) : ∀ᶠ k in atTop, q k (σ.toHomUnits γ) ^ d ≠ 1 := by
    contrapose! inf
    have e : σ (γ ^ d) = 1 := Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun k => by
      obtain ⟨k', l, e⟩ := frequently_atTop.1 inf k
      rw [← map_pow, ← map_pow, ← map_one (q k')] at e
      rw [← PadicInt.cast_toZModPow k k' l, ← PadicInt.cast_toZModPow k k' l]
      exact congrArg (fun x : GL _ _ => ZMod.cast (x i j)) e
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨d, h, map_pow f γ d ▸ Units.ext (ker _ (Matrix.ext fun i j => Rat.cast_injective (α := ℚ_[p]) ?_))⟩
    rw [← lift, e]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  obtain ⟨d, hd⟩ := exists_nat_ge (2 * Real.pi / ε)
  obtain ⟨k, hk⟩ := ((Set.finite_Ioo 0 d).eventually_all.2 fun d h => ne d h.1).exists
  obtain ⟨g, hg⟩ := exists_eigen (q k (σ.toHomUnits γ)) unit <| (div_le_iff₀' pos).1 <| hd.trans <| Nat.cast_le.2 <|
    not_lt.1 fun l => hk _ ⟨orderOf_pos _, l⟩ (pow_orderOf_eq_one _)
  refine ⟨.map g ⟨q k, fun y => ?_, Set.toFinite _⟩, fun x => by have := hg (q k x); rwa [← MonoidHom.map_mul] at this⟩
  convert MeasurableSet.iInter fun i => .iInter fun j => (((isLocallyConstant_mod p k).comp_continuous (cont i j)).isOpen_fiber (y i j)).measurableSet
  ext x; simp [Matrix.GeneralLinearGroup.ext_iff]; rfl

end RamanujanBound.Labels
