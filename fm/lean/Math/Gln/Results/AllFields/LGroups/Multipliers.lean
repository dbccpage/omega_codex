import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SymmetricExteriorSquares
import Gln.Results.Clauses.GaloisRepresentations.LGroup.AsaiLifts
import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
namespace Multipliers₂

section
variable {G E E' : Type} [Field E] [Field E'] {n : ℕ}

theorem map_form (s : E ≃+* E') (H : G → Prop) (a b : G → Matrix (Fin n) (Fin n) E) (ν : G → E) (c : E) (q : Matrix (Fin n) (Fin n) E) (ε : ℤ) :
    (∃ J ≠ 0, (∀ g, H g → (a g)ᵀ * J * b g = ν g • J) ∧ c • Jᵀ = ε • (J * q)) ↔
      ∃ J ≠ 0, (∀ g, H g → ((a g).map s)ᵀ * J * (b g).map s = s (ν g) • J) ∧ s c • Jᵀ = ε • (J * q.map s) := by
  let S : Matrix (Fin n) (Fin n) E ≃+* Matrix (Fin n) (Fin n) E' := s.mapMatrix
  refine S.toEquiv.exists_congr fun K => and_congr (map_ne_zero_iff S S.injective).symm (and_congr (forall₂_congr fun g _ => ?_) ?_)
  · refine S.injective.eq_iff.symm.trans (iff_of_eq (congrArg₂ Eq ?_ (Matrix.ext fun i j => map_mul s _ _)))
    rw [map_mul, map_mul]
    rfl
  · refine S.injective.eq_iff.symm.trans (iff_of_eq (congrArg₂ Eq (Matrix.ext fun i j => map_mul s _ _) ?_))
    rw [map_zsmul, map_mul]
    rfl

theorem isUnit [Group G] {ρ : G →* GL (Fin n) E} (i : IsIrreducible ρ) {J : Matrix (Fin n) (Fin n) E} (ne : J ≠ 0)
    (h : ∀ g, ∃ (X : GL (Fin n) E) (c : E), (ρ g).valᵀ * J * X.val = c • J) : IsUnit J := by
  rcases i.2 (LinearMap.ker J.vecMulLinear) (fun g v (z : v ᵥ* J = 0) => by
    obtain ⟨X, c, e⟩ := h g
    show ((ρ g).val *ᵥ v) ᵥ* J = 0
    rw [vecMul_mulVec, (Units.eq_mul_inv_iff_mul_eq X).2 e, ← vecMul_vecMul, vecMul_smul, z, smul_zero, zero_vecMul]) with e | e
  · exact vecMul_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)
  · exact (ne (ext_iff_vecMul.2 fun v => (e.ge trivial : v ᵥ* J = 0).trans (vecMul_zero v).symm)).elim
end

variable {k K : Fld} [NumberField k] [NumberField K] {s : GQ} {θ : K ≃+* K} {η : Hecke k} {ε : ℤˣ} {m : ℕ} {A B Y : Isob k} {π π' : CF k}

def heckeTwist₂ (χ : Hecke k) (π : CF k) : CF k := cf (π.f.tw χ) π.2

theorem tw_inv (χ : Hecke k) (π : CF k) : heckeTwist₂ (χ.pow (-1)) (heckeTwist₂ χ π) = π ∧ heckeTwist₂ χ (heckeTwist₂ (χ.pow (-1)) π) = π :=
  ⟨congrArg (cf · π.2) ((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw π.f _ _).trans (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π.f fun x => by simp [Hecke.pow, Hecke.mul])),
    congrArg (cf · π.2) ((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw π.f _ _).trans (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π.f fun x => by simp [Hecke.pow, Hecke.mul]))⟩

theorem tw_inj (χ : Hecke k) : Function.Injective (heckeTwist₂ χ) := Function.LeftInverse.injective fun π => (tw_inv χ π).1

theorem tw_one (χ : Hecke k) : heckeTwist₂ χ (normPower k 0) = cf χ.cusp one_pos :=
  (congrArg (heckeTwist₂ χ) (LFunctionPoles.twist_zero _)).trans (congrArg (cf · one_pos) (Hecke.one_tw χ))

theorem exists_unitary (τ : CF k) : ∃ (x : ℝ) (τ₀ : CF k), τ₀.f.Unitary ∧ τ = normTwist x τ₀ :=
  let ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary τ.2 τ.f
  ⟨x, cf π₀ τ.2, u, congrArg (cf · τ.2) e⟩

section
variable (pr : Products) (po : Poles)
include pr

theorem twist (h : IsProduct A B Y) (χ : Hecke k) : IsProduct A (twI χ B) (twI χ Y) := by
  refine (((pr k A).1 _).2 _).1.2 ?_
  filter_upwards [h.weak, ((pr k B).2.1 χ).weak, ((pr k Y).2.1 χ).weak] with v a b c
  rw [c, b, a, LFunctionPoles.tens_assoc]

include po

theorem count_unit (u : π.f.Unitary) (h : IsProduct {π} {π'} Y) : Y.count (normPower k 0) = if π' = MainClauses.ArithmeticGeometry.contragredient π then 1 else 0 := by
  by_cases u' : π'.f.Unitary
  · have := SymmetricExteriorSquares.count pr po h (Pairs.unit u) (Pairs.unit u') 0
    rw [Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_singleton, LFunctionPoles.count_poles, ofReal_zero, zero_mul, neg_zero, LFunctionPoles.twist_zero] at this
    exact this.trans (if_congr eq_comm rfl rfl)
  have ne : π' ≠ MainClauses.ArithmeticGeometry.contragredient π := fun e => u' (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (Pairs.unit u) π' (Multiset.mem_singleton.2 e))
  rw [ite_eq_right ne, Multiset.count_eq_zero]
  obtain ⟨y, π₁, u₁, rfl⟩ := exists_unitary π'
  obtain ⟨Z, z, -⟩ := ((pr k {π₁}).1 {π}).1
  obtain rfl := ((pr k _).1 _).1.unique (z.twist y) h.symm
  refine fun j => u' ?_
  obtain ⟨ξ, a, e⟩ := Multiset.mem_map.1 j
  have o : (normTwist y ξ).f.Unitary := (e.trans (LFunctionPoles.twist_zero _)).symm ▸ LFunctionPoles.one_unitary
  rw [CyclicBaseChange.ExponentSymmetry.x_zero compatibilityPrerequisites_holds.inn ξ.f ξ.2 (((((pr k _).1 _).2 _).2 z).2 (Pairs.unit u₁) (Pairs.unit u) ξ a) y o, ofReal_zero, LFunctionPoles.twist_zero]
  exact u₁

theorem count_one (h : IsProduct {π} {π'} Y) : Y.count (normPower k 0) = if π' = MainClauses.ArithmeticGeometry.contragredient π then 1 else 0 := by
  obtain ⟨x, π, u, rfl⟩ := exists_unitary π
  have p := ((h.twist (-x)).symm.twist x).symm
  simp only [Multiset.map_singleton, Multiset.map_map, Function.comp_def, LFunctionPoles.twist_twist, ofReal_neg, add_neg_cancel, neg_add_cancel, LFunctionPoles.twist_zero, Multiset.map_id'] at p
  have d : MainClauses.ArithmeticGeometry.contragredient (normTwist x π) = normTwist (-x) (MainClauses.ArithmeticGeometry.contragredient π) := congrArg (cf · π.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs _ _)
  refine (count_unit pr po u p).trans (if_congr ?_ rfl rfl)
  rw [d, LFunctionPoles.twist_eq_iff (-x), neg_neg]

theorem count (h : IsProduct {π} {π} Y) (χ : Hecke k) : Y.count (cf χ.cusp one_pos) = if {π} = twI χ (dualI {π}) then 1 else 0 := by
  rw [← Multiset.count_map_eq_count' _ Y (tw_inj (χ.pow (-1))), ← tw_one, (tw_inv ..).1]
  refine (count_one (π' := heckeTwist₂ (χ.pow (-1)) π) pr po (twist pr h _)).trans (if_congr (.trans ?_ (Multiset.singleton_inj (b := heckeTwist₂ χ (MainClauses.ArithmeticGeometry.contragredient π))).symm) rfl rfl)
  rw [← (tw_inj χ).eq_iff, (tw_inv ..).2]
end

section
variable (ex : ExactOperations) (po : Poles) {c : Qb ≃ₐ[k] AlgebraicClosure k} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : FunctorialOperations.Rep k ℓ m} {μ : FunctorialOperations.Rep k ℓ 1}
  (q : Corresponds c σ τ Y)
include po q

theorem fixed : normPower k 0 ∈ Y ↔ ∃ x ≠ 0, ∀ g, (τ g).val *ᵥ x = x := by
  obtain ⟨l, W, bot, top, min⟩ := FontaineMazurTheory.exists_series_minimal (stable := fun U : Submodule (PadicAlgCl ℓ) (Fin m → PadicAlgCl ℓ) => ∀ g, ∀ v ∈ U, (τ g).val *ᵥ v ∈ U) (fun _ _ _ => trivial) ⊥
  have fin : {i | i < l ∧ ∀ g, ∀ v ∈ W (i + 1), (τ g).val *ᵥ v - tateCharacter k ℓ 0 g • v ∈ W i}.Finite := (Set.finite_lt_nat l).subset fun _ => And.left
  have e := (po.2.2.2.2 k ℓ σ m τ Y q.geometric.continuous q.algebraic q.weak).1 0 l W bot top min
  rw [Int.cast_zero, neg_zero] at e
  rw [← Multiset.count_pos, e, Set.ncard_pos fin]
  refine (SymmetricExteriorSquares.series_iff (fun g => (τ g).val) _ q.semisimple bot top min).trans ?_
  simp only [tateCharacter, neg_zero, zpow_zero, one_smul]

include ex
variable (p : Corresponds c σ μ {π})
include p

theorem vector : π ∈ Y ↔ ∃ x ≠ 0, ∀ g, (τ g).val *ᵥ x = (μ g).val.det • x := by
  obtain ⟨-, E, pr, -, -, -, -, du, T, -⟩ := ex
  have d := (du k c ℓ 1 σ μ _ p).1
  obtain ⟨χ, hχ, -⟩ := (T k c ℓ 1 σ μ _ p).1 _ d.geometric
  have key {m} {τ : FunctorialOperations.Rep k ℓ m} {Y} (q : Corresponds c σ τ Y) : normPower k 0 ∈ twI χ Y ↔ ∃ x ≠ 0, ∀ g, (τ g).val *ᵥ x = (μ g).val.det • x := by
    obtain ⟨χ', hχ', τ', e, q'⟩ := (T k c ℓ m σ τ _ q).1 _ d.geometric
    have o := ((E k c ℓ σ).2 1 _ d.geometric d.semisimple).1.unique hχ' hχ
    rw [((pr k Y).1 _).1.unique ((pr k Y).2.1 χ) (o ▸ (pr k Y).2.1 χ'), fixed po q']
    refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun g => ?_
    have i : (dual μ g).val 0 0 = (μ g).val.det⁻¹ := (det_fin_one (μ g)⁻¹.val).symm.trans (eq_inv_of_mul_eq_one_left (by rw [← det_mul, Units.inv_mul, det_one]))
    rw [e, i, smul_mulVec, inv_smul_eq_iff₀ ((isUnit_iff_isUnit_det _).1 (μ g).isUnit).ne_zero]
  have o : normPower k 0 = heckeTwist₂ χ π := Multiset.mem_singleton.1 ((key p).2 ⟨1, one_ne_zero, fun g => funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [mulVec, dotProduct]⟩)
  rw [← key q, o]
  exact (Multiset.mem_map_of_injective (tw_inj χ)).symm

theorem covector : π ∈ Y ↔ ∃ x ≠ 0, ∀ g, (τ g).valᵀ *ᵥ x = (μ g).val.det • x := by
  have du := ex.2.2.2.2.2.2.2.1
  refine (Multiset.mem_map_of_injective (Function.Involutive.injective LFunctionPoles.dual_dual)).symm.trans
    ((vector (π := MainClauses.ArithmeticGeometry.contragredient π) ex po (du k c ℓ m σ τ _ q).1 (du k c ℓ 1 σ μ _ p).1).trans
      (exists_congr fun x => and_congr_right fun _ => (Equiv.inv _).forall_congr fun g => ?_))
  rw [Equiv.inv_apply, map_inv, map_inv, ← det_transpose (μ g)⁻¹.val]
  rfl
end

open Quadratic in
theorem forms (C : CycExt k K 2 s θ η) {G : Type} [Group G] {n : Fin 1 → ℕ} (ψ : G →* ComplexLGroup k (fun _ => K) n) {r : _ →* GL (Fin m) ℂ} (h : IsAsai r 0 ε) {y : G}
    (hy : ((ψ y).right : GQ) ∉ Gal K) (ν : G → ℂ) (hν : ∀ g g', ν (g * g') = ν g * ν g') :
    (∃ w ≠ 0, ∀ g, w ᵥ* (r (ψ g)).val = ν g • w) ↔ ∃ J ≠ 0, (∀ g, ((ψ g).right : GQ) ∈ Gal K → ((ψ g).left 0 (1 : Gal k)).valᵀ * J * ((ψ (y * g * y⁻¹)).left 0 (1 : Gal k)).val = ν g • J) ∧
      ν y • Jᵀ = (ε : ℤ) • (J * ((ψ (y * y)).left 0 (1 : Gal k)).val) := by
  obtain ⟨ne, all, act⟩ := points C
  obtain ⟨e, h⟩ := h
  obtain ⟨Φ, z, F⟩ := form ne all e
  have sm (c : ℂ) (w) : Φ (c • w) = c • Φ w := by
    have := (F (c • 1) 1 1 c w).1 fun p q => by
      have : p = q ↔ p (1 : Gal k) = q (1 : Gal k) ∧ p (gen C) = q (gen C) := ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun e => funext fun t => (all t).elim (· ▸ e.1) (· ▸ e.2)⟩
      simp only [Matrix.smul_apply, one_apply, e.apply_eq_iff_eq, this, smul_eq_mul, ite_and, ite_mul, one_mul, zero_mul]
    rwa [vecMul_smul, vecMul_one, transpose_one, one_mul, mul_one] at this
  have mul (g g' t) : (ψ (g * g')).left 0 t = (ψ g).left 0 t * (ψ g').left 0 ((ψ g).right⁻¹ • t) := by
    rw [map_mul]
    rfl
  have key (w J) (j : Φ w = J * ((ψ y).left 0 (1 : Gal k)).val) : (w ≠ 0 ∧ ∀ g, w ᵥ* (r (ψ g)).val = ν g • w) ↔ J ≠ 0 ∧
      (∀ g, ((ψ g).right : GQ) ∈ Gal K → ((ψ g).left 0 (1 : Gal k)).valᵀ * J * ((ψ (y * g * y⁻¹)).left 0 (1 : Gal k)).val = ν g • J) ∧
      ν y • Jᵀ = (ε : ℤ) • (J * ((ψ (y * y)).left 0 (1 : Gal k)).val) := by
    refine and_congr (by rw [Ne, ← Φ.apply_eq_iff_eq, z, j, Units.mul_left_eq_zero]) (Iff.trans (b := (∀ g, ((ψ g).right : GQ) ∈ Gal K → w ᵥ* (r (ψ g)).val = ν g • w) ∧ w ᵥ* (r (ψ y)).val = ν y • w)
      ⟨fun a => ⟨fun g _ => a g, a y⟩, fun a g => by_cases (a.1 g) fun j => ?_⟩ (and_congr (forall₂_congr fun g a => ?_) ?_))
    · rw [← mul_inv_cancel_left y g, map_mul, map_mul, Units.val_mul, ← vecMul_vecMul, a.2, hν, smul_vecMul, mul_smul]
      refine congrArg _ (a.1 _ ?_)
      rw [map_mul, map_inv]
      exact ((index C).2 (ψ y).right⁻¹ _).2 (iff_of_false (fun i => hy (inv_mem_iff.1 i)) j)
    · have c : ((ψ (y * g * y⁻¹)).right : GQ) ∈ Gal K := by
        rw [map_mul, map_mul, map_inv]
        exact (Transfer.Desc.galOver C).2 _ (ψ y).right.2 _ a
      have q := mul (y * g * y⁻¹) y (1 : Gal k)
      rw [inv_mul_cancel_right, mul, (act _).1 c, ((act _).2 hy).1] at q
      rw [← Φ.apply_eq_iff_eq, (F _ ((ψ g).left 0 (1 : Gal k)).val ((ψ g).left 0 (gen C)).val 1 w).1 fun p q => by rw [h, ite_eq_left a, two ne all, (act _).1 a, (act _).1 a],
        one_smul, sm, j, mul_assoc, mul_assoc, ← Units.val_mul, q, Units.val_mul, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, Units.mul_left_inj]
    · rw [← Φ.apply_eq_iff_eq, ← transpose_inj, (F _ ((ψ y).left 0 (1 : Gal k)).val ((ψ y).left 0 (gen C)).val (ε : ℤ) w).2 fun p q => by
        rw [h, ite_eq_right hy, two ne all, ((act _).2 hy).1, ((act _).2 hy).2],
        sm, j, mul, ((act _).2 hy).1, transpose_smul, transpose_mul, mul_assoc, ← mul_smul_comm, ← mul_smul_comm (ν y), ((isUnit_transpose _).2 (Units.isUnit _)).mul_right_inj,
        Int.cast_smul_eq_zsmul, mul_assoc, Units.val_mul, eq_comm]
  exact ⟨fun ⟨w, a⟩ => ⟨_, (key w _ (Units.inv_mul_cancel_right _ _).symm).1 a⟩, fun ⟨J, a⟩ => ⟨_, (key _ J (Φ.apply_symm_apply _)).2 a⟩⟩

open Quadratic in
theorem asai (L : LGroupGaloisRepresentationsTheorem) (po : Poles) (C : CycExt k K 2 s θ η) {B : Isob K} {x : ℝ} {c j} {ℓ n : ℕ} [Fact ℓ.Prime] {σ} {τ : FunctorialOperations.Rep K ℓ n} {μ : FunctorialOperations.Rep k ℓ 1}
    (u : AutomorphicTensorProduct.Unit B) (rk : AutomorphicTensorProduct.rank B = n) (h : IsAsaiLift k ε B x Y) (t : Corresponds j σ τ (B.map (normTwist x))) (irr : IsIrreducible τ) (p : Corresponds c σ μ {π}) :
    π ∈ Y ↔ ∃ J, IsUnit J ∧ (∀ g ∈ Gal K, (matrixAt j τ g)ᵀ * J * matrixAt j τ (s * g * s⁻¹) = (matrixAt c μ g).det • J) ∧
      (matrixAt c μ s).det • Jᵀ = (ε : ℤ) • (J * matrixAt j τ (s * s)) := by
  subst rk
  obtain ⟨ex, -, -, -, R, S, -, -, -, F, -⟩ := L
  obtain ⟨m, r, a, l⟩ := h
  obtain ⟨ρ, e⟩ := (S k 1 (fun _ => K) (fun _ => C.le) ℓ c (fun _ => j) σ fun _ => AutomorphicTensorProduct.rank B).1 fun _ => τ
  have q := ((F k 1 (fun _ => K) (fun _ => C.le) ℓ c (fun _ => j) σ (fun _ => B) (fun _ => x) ρ (fun _ => u) ⟨_, e, fun _ => t⟩ m r
    (((R k 1 (fun _ => K) (fun _ => C.le) _ 0).2.2 m r).2 ε a).2.1).1 Y).2 l
  let ψ := (toComplex σ.toRingHom).comp ρ.1
  have rt (g) : (ψ g).right = g := ρ.2 g
  have cj (g) (i : g ∈ Gal K) : s * g * s⁻¹ ∈ Gal K := (Transfer.Desc.galOver C).2 _ C.mem _ i
  have lt (g : Gal k) (i : (g : GQ) ∈ Gal K) : ((ψ g).left 0 (1 : Gal k)).val = (matrixAt j τ g).map σ := by
    rw [matrixAt, dif_pos i, show τ _ = _ from e 0 ((gal j).symm ⟨g, i⟩) g (by rw [MulEquiv.apply_symm_apply])]
    rfl
  have at' (g : Gal k) : matrixAt c μ g = (μ ((gal c).symm g)).val := dif_pos g.2
  have f := forms C ψ a (y := gen C) (by rw [rt]; exact (index C).1) (fun g => σ (matrixAt c μ g).det) fun g g' => by
    rw [at', at', at', map_mul, map_mul, Units.val_mul, det_mul, map_mul]
  rw [lt _ (((index C).2 (gen C) (gen C)).2 .rfl)] at f
  refine (covector ex.1 po q p).trans ((SymmetricExteriorSquares.map_vector σ _ _).trans (.trans (exists_congr fun w => and_congr_right fun _ => (gal c).toEquiv.forall_congr fun g => ?_)
    (f.trans (.trans (exists_congr fun J => and_congr_right fun _ => and_congr_left fun _ => ?_)
      ((map_form σ (· ∈ Gal K) (matrixAt j τ) (fun g => matrixAt j τ (s * g * s⁻¹)) (fun g => (matrixAt c μ g).det) (matrixAt c μ s).det (matrixAt j τ (s * s)) ε).symm.trans
        (exists_congr fun J => and_congr_left fun z => ⟨fun ne => isUnit irr ne fun g => ?_, fun i => ?_⟩))))))
  · have : (composite c σ ρ r g).valᵀ.map σ = (r (ψ (gal c g))).valᵀ := Matrix.ext fun _ _ => σ.apply_symm_apply _
    rw [this, mulVec_transpose, at']
    exact iff_of_eq (congrArg (fun g' => _ = σ (μ g').val.det • w) ((gal c).symm_apply_apply g).symm)
  · simp only [rt]
    refine ⟨fun b g i => ?_, fun b g i => ?_⟩
    · have := b ⟨g, CharactersWithLocalConditions.Gal_anti C.le i⟩ i
      rwa [lt _ i, lt _ (cj g i)] at this
    · rw [lt _ i, lt _ (cj g i)]
      exact b g i
  · have := z.1 _ (gal j g).2
    rw [matrixAt, matrixAt, dif_pos (gal j g).2, dif_pos (cj _ (gal j g).2), Subtype.coe_eta, MulEquiv.symm_apply_apply] at this
    exact ⟨_, _, this⟩
  · have : Nonempty (Fin (AutomorphicTensorProduct.rank B)) := ⟨⟨0, irr.1⟩⟩
    exact i.ne_zero

end Multipliers₂
open Multipliers₂

theorem multipliers (L : LGroupGaloisRepresentationsTheorem) (po : Poles) (rec : IsobaricReciprocity) : Multipliers := by
  have rk {k : Fld} [NumberField k] (π : CF k) : AutomorphicTensorProduct.rank {π} = π.rk := by simp [AutomorphicTensorProduct.rank]
  refine ⟨fun k _ π m r Y h χ => ⟨?_, fun c ℓ _ σ ρ μ ε p p' => ?_⟩, fun k K _ _ s θ η C π x ε Y χ c j ℓ _ σ τ μ u h t p =>
    Multipliers₂.asai L po C (Pairs.unit u) (rk π) h t (((rec.2 K j ℓ σ).compatible _ τ _ t.geometric t.semisimple t.weak).2.1.2 rfl) p⟩
  · rw [← Multiset.count_add]
    exact Multipliers₂.count L.1.1.2.2.1 po ((L.2.2.2.2.2.2.2.2.2.2.2.2.2 k _ {π} (rk π)).2 m r Y h).1 χ
  · obtain ⟨τ, e, q, -⟩ := L.1.2.1.2.2.2.2.2.2.2 k c ℓ _ σ ρ _ p _ _ (SymmetricExteriorSquares.square (h ε).1).1
    have irr := ((rec.2 k c ℓ σ).compatible _ ρ _ p.geometric p.semisimple p.weak).2.1.2 rfl
    rw [← SymmetricExteriorSquares.form_iff ρ irr.1 irr.2, SymmetricExteriorSquares.map_tensor σ]
    refine (vector L.1.1 po ((q _).2 (h ε).2) p').trans ((SymmetricExteriorSquares.map_vector σ _ _).trans ?_)
    have := (SymmetricExteriorSquares.square (h ε).1).2.eigen (fun g => GeneralLinearGroup.map σ.toRingHom (ρ g)) fun g => σ (μ g).val.det
    simp only [← e, Int.cast_smul_eq_zsmul] at this
    exact this

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
