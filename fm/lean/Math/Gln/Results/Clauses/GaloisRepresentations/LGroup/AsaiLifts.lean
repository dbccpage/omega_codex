import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters
import Gln.Results.Clauses.AutomorphicForms.Transfer.GaloisExtensions
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.AutomorphicForms.Transfer.MackeyCriterion
import Gln.Results.Clauses.AutomorphicForms.Transfer.UnitaryCyclicDescent
import Gln.Results.Clauses.AutomorphicForms.Transfer.CyclicInductionCriterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI)
open BaseChangeAndInduction (cjI ov twistOrbitSum)
namespace Quadratic

section
variable {G T : Type} [Group G] {m n : ℕ} {o s : T}

theorem fixed {ρ : G →* Lift.U m} {R : G → GL (Fin m) ℂ} {M : GL (Fin m) ℂ} (e : ∀ g, R g = M * Unitary.toUnits (ρ g) * M⁻¹) :
    0 < Transfer.multiplicity ρ (1 : G →* ℂ) ↔ ∃ w ≠ 0, ∀ g, w ᵥ* (R g).val = w := by
  have st (v : Fin m → ℂ) (g) : star ((ρ g).val *ᵥ v) = star v ᵥ* (ρ g⁻¹).val := by
    rw [star_mulVec, map_inv]
    rfl
  have val (g) : (R g).val = M.val * ((ρ g).val * (M⁻¹).val) := by
    rw [e, mul_assoc]
    rfl
  have mem (v) : v ∈ (⨅ g, LinearMap.ker ((ρ g).val - (1 : G →* ℂ) g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ)) ↔ ∀ g, (ρ g).val *ᵥ v = v := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, MonoidHom.one_apply, one_smul, one_mulVec, sub_eq_zero]
  refine Module.finrank_pos_iff_exists_ne_zero.trans ⟨fun ⟨⟨v, hv⟩, ne⟩ => ⟨star v ᵥ* (M⁻¹).val, fun z => ne (Subtype.ext ?_), fun g => ?_⟩,
    fun ⟨w, ne, h⟩ => ⟨⟨star (w ᵥ* M.val), (mem _).2 fun g => star_injective ?_⟩, fun z => ne ?_⟩⟩
  · have := congrArg (· ᵥ* M.val) z
    simp only [vecMul_vecMul, Units.inv_mul, vecMul_one, zero_vecMul] at this
    exact star_eq_zero.1 this
  · rw [vecMul_vecMul, val, Units.inv_mul_cancel_left, ← vecMul_vecMul, ← inv_inv g, ← st, (mem v).1 hv]
  · rw [st, star_star]
    nth_rw 2 [← h g⁻¹]
    rw [vecMul_vecMul, vecMul_vecMul, val, mul_assoc, Units.inv_mul_cancel_right]
  · have := congrArg (· ᵥ* (M⁻¹).val) (star_eq_zero.1 (congrArg Subtype.val z))
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using this

omit [Group G] in
theorem move {H : G → Prop} {f f' : G → LocalLanglandsTheory.Mat n} {A : LocalLanglandsTheory.Mat n} (u : IsUnit A) (e : ∀ g, H g → f g * A = A * f' g) {c : G → G} (hc : ∀ g, H g → H (c g)) {q : G} (hq : H q) {ε : ℤ} :
    (∃ J ≠ 0, (∀ g, H g → (f g)ᵀ * J * f (c g) = J) ∧ Jᵀ = ε • (J * f q)) → ∃ J ≠ 0, (∀ g, H g → (f' g)ᵀ * J * f' (c g) = J) ∧ Jᵀ = ε • (J * f' q) := by
  rintro ⟨J, ne, a, b⟩
  refine ⟨Aᵀ * (J * A), fun z => ne (u.mul_left_eq_zero.1 (((isUnit_transpose A).2 u).mul_right_eq_zero.1 z)), fun g m => ?_, ?_⟩
  · rw [← mul_assoc _ Aᵀ, ← transpose_mul, ← e g m, transpose_mul, mul_assoc, mul_assoc J, ← e _ (hc g m), mul_assoc, ← mul_assoc (f g)ᵀ, ← mul_assoc _ _ A, a g m]
  · rw [transpose_mul, transpose_mul, transpose_transpose, b, mul_assoc, mul_assoc, mul_assoc J A, ← e q hq, smul_mul_assoc, mul_smul_comm, mul_assoc]

variable (ne : o ≠ s) (all : ∀ t, t = o ∨ t = s)
include ne all

theorem two (f : T → ℂ) : ∏ᶠ t, f t = f o * f s :=
  (finprod_eq_prod_of_mulSupport_subset f (s := {o, s}) fun t _ => by simpa using all t).trans (Finset.prod_pair ne)

theorem form (e : (T → Fin n) ≃ Fin m) : ∃ Φ : (Fin m → ℂ) ≃ LocalLanglandsTheory.Mat n, Φ 0 = 0 ∧ ∀ (M : LocalLanglandsTheory.Mat m) (a b : LocalLanglandsTheory.Mat n) (c : ℂ) w,
    ((∀ p q, M (e p) (e q) = c * (a (p o) (q o) * b (p s) (q s))) → Φ (w ᵥ* M) = c • (aᵀ * Φ w * b)) ∧
    ((∀ p q, M (e p) (e q) = c * (a (p o) (q s) * b (p s) (q o))) → (Φ (w ᵥ* M))ᵀ = c • (aᵀ * Φ w * b)) := by
  obtain ⟨E, e₁, e₂⟩ : ∃ E : Fin n × Fin n ≃ (T → Fin n), (∀ x, E x o = x.1) ∧ ∀ x, E x s = x.2 :=
    ⟨⟨fun x t => if t = o then x.1 else x.2, fun p => (p o, p s), fun x => by simp [ne.symm], fun p => funext fun t => by rcases all t with rfl | rfl <;> simp [ne.symm]⟩,
      fun _ => ite_eq_left rfl, fun _ => ite_eq_right ne.symm⟩
  refine ⟨⟨fun w => of fun i j => w (e (E (i, j))), fun N x => N (E.symm (e.symm x)).1 (E.symm (e.symm x)).2, fun w => funext fun x => by simp, fun N => by ext; simp⟩, rfl,
    fun M a b c w => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> ext i j
  · show ∑ x, w x * M x (e (E (i, j))) = c * ∑ l, (∑ l', a l' i * w (e (E (l', l)))) * b l j
    rw [← (E.trans e).sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.trans_apply, h, e₁, e₂, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · show ∑ x, w x * M x (e (E (j, i))) = c * ∑ l, (∑ l', a l' i * w (e (E (l', l)))) * b l j
    rw [← (E.trans e).sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.trans_apply, h, e₁, e₂, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end

variable {k K : Fld} [NumberField k] [NumberField K] {s : GQ} {θ : K ≃+* K} {η : Hecke k} {ε : ℤˣ} {m : ℕ}

theorem localLFactorInv_add_eq_mul (A B : Isob k) (v z) : localLFactorInv (A + B) v z = localLFactorInv A v z * localLFactorInv B v z := by
  rw [(Loc.prods _ v z).1, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v z).1, ← (Loc.prods _ v z).1]
theorem linvInf_add (A B : Isob k) : inverseArchimedeanLFactor (A + B) = inverseArchimedeanLFactor A * inverseArchimedeanLFactor B := by
  funext z
  rw [← LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.shifts_bind, Multiset.add_bind, ← LocalLanglandsTheory.Arch.shifts_bind, ← LocalLanglandsTheory.Arch.shifts_bind, Multiset.map_add, Multiset.prod_add,
    LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, Pi.mul_apply]
theorem epsilon_add {A B : Isob k} (a : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1) (b : ∀ᶠ v in cofinite, localEpsilonFactor B v = 1) : epsilon (A + B) = epsilon A * epsilon B := by
  funext z
  have e (v) : localEpsilonFactor (A + B) v z = localEpsilonFactor A v z * localEpsilonFactor B v z := by
    rw [(Loc.prods _ v z).2.2, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v z).2.2, ← (Loc.prods _ v z).2.2]
  simp only [epsilon, e, Pi.mul_apply]
  rw [finprod_mul_distrib ((eventually_cofinite.1 a).subset fun v j e => j (congrFun e z)) ((eventually_cofinite.1 b).subset fun v j e => j (congrFun e z)),
    LocalLanglandsTheory.Arch.eps_prod, Multiset.map_add, Multiset.prod_add, ← LocalLanglandsTheory.Arch.eps_prod, ← LocalLanglandsTheory.Arch.eps_prod, mul_mul_mul_comm]

theorem pow_one' : η.pow (1 : ℕ) = η := Hecke.ext' fun x => by simp [Hecke.pow]
theorem orbit (A : Isob k) : twistOrbitSum η 2 A = A + twI η A := by
  rw [twistOrbitSum, Finset.sum_range_succ, Finset.sum_range_one, pow_one']
  refine congrArg (· + _) ((Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' A))
  exact congrArg (AutomorphicTensorProduct.cf · π.2) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π.f fun x => by simp [Hecke.pow])

omit [NumberField K] in
theorem isUnit {D : Datum} {ρ : D.Z → LocalLanglandsTheory.Mat m} (i : LocalLanglandsTheory.Irreducible K D ρ) {J : LocalLanglandsTheory.Mat m} (ne : J ≠ 0) (h : ∀ g, D.H (inc K) g → ∃ X, (ρ g)ᵀ * J = J * X) : IsUnit J := by
  rcases i.2 (LinearMap.ker J.vecMulLinear) (fun g a v (z : v ᵥ* J = 0) => by
    obtain ⟨X, e⟩ := h g a
    show (ρ g *ᵥ v) ᵥ* J = 0
    rw [vecMul_mulVec, e, ← vecMul_vecMul, z, zero_vecMul]) with e | e
  · exact vecMul_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)
  · exact (ne (ext_iff_vecMul.2 fun v => (e.ge trivial : v ᵥ* J = 0).trans (vecMul_zero v).symm)).elim

theorem lift (L : ComplexLifts) (A : Algebraic) (R : Representations) (le : k ≤ K) {B : Isob K} {Y : Isob k} (u : AutomorphicTensorProduct.Unit B) (h : IsAsaiLift k ε B 0 Y) :
    ∃ (m : ℕ) (r : _ →* GL (Fin m) ℂ) (r₀ : _), IsAsai r 0 ε ∧ IsUnitaryForm r r₀ ∧ Transfer.IsLift (E := fun _ : Fin 1 => K) (f := fun _ => B) r₀ Y := by
  obtain ⟨m, r, a, l⟩ := h
  obtain ⟨-, al, ce, -⟩ := ((R k 1 (fun _ => K) (fun _ => le) _ 0).2.2 m r).2 ε a
  obtain ⟨-, ⟨r₀, f⟩, -, H⟩ := ((L k 1 (fun _ => K) (fun _ => B) fun _ => ⟨le, u⟩).2.2.2 fun _ => 0).2 m r ((A k 1 _ (fun _ => le) _ m r).1 al)
  obtain ⟨Y₀, y, -, -, e, -⟩ := (H Y l).2 r₀ _ f (ce _)
  obtain rfl : Y = Y₀ := by
    rw [e, mul_zero, ofReal_zero]
    exact (Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_zero π).trans (Multiset.map_id' _)
  exact ⟨m, r, r₀, a, f, y⟩

variable (C : CycExt k K 2 s θ η)
include C

theorem index : s ∉ Gal K ∧ ∀ g h : Gal k, (g : GQ) * h ∈ Gal K ↔ ((g : GQ) ∈ Gal K ↔ (h : GQ) ∈ Gal K) := by
  obtain ⟨ξ, h, e⟩ := C.hom
  refine ⟨fun j => absurd (e.symm.trans ((h ⟨s, C.mem⟩).2 j)) (by decide), fun a b => ?_⟩
  rw [← h, ← h, ← Subgroup.coe_mul, ← h, map_mul]
  generalize ξ a = x
  generalize ξ b = y
  revert x y
  decide

theorem mem_iff (g a b : Gal k) : (a : GQ)⁻¹ * g * b ∈ Gal K ↔ (((a : GQ) ∈ Gal K ↔ (g : GQ) ∈ Gal K) ↔ (b : GQ) ∈ Gal K) :=
  ((index C).2 (a⁻¹ * g) b).trans (iff_congr (((index C).2 a⁻¹ g).trans (iff_congr inv_mem_iff .rfl)) .rfl)

abbrev gen : Gal k := ⟨s, C.mem⟩

theorem points : ((1 : Gal k) : Emb k K) ≠ gen C ∧ (∀ t : Emb k K, t = (1 : Gal k) ∨ t = gen C) ∧ ∀ g : Gal k, ((g : GQ) ∈ Gal K → ∀ t : Emb k K, g⁻¹ • t = t) ∧
    ((g : GQ) ∉ Gal K → g⁻¹ • ((1 : Gal k) : Emb k K) = gen C ∧ g⁻¹ • (gen C : Emb k K) = (1 : Gal k)) := by
  have act (g a b : Gal k) := (FunctorialityConsequences.fix_iff (Δ := Gal K) g a b).trans (mem_iff C g a b)
  have o : ((1 : Gal k) : GQ) ∈ Gal K := one_mem _
  have n : (gen C : GQ) ∉ Gal K := (index C).1
  have eq (a b : Gal k) := act 1 a b
  simp only [inv_one, one_smul] at eq
  refine ⟨by rw [Ne, eq]; tauto, fun t => ?_, fun g => ⟨fun j t => ?_, fun j => by rw [act, act]; tauto⟩⟩ <;> induction t using QuotientGroup.induction_on
  · rw [eq, eq]
    tauto
  · rw [act]
    tauto

theorem degree (T : Transfers) : k.relfinrank K = 2 := by
  obtain ⟨-, -, bc, ai, -, -, -, -, -, cy, -⟩ := id T
  obtain ⟨⟨X, x, -⟩, b⟩ := bc k K C.le {normPower k (-((0 : ℝ) * I))}
  have := (((ai k K C.le X).2 _).2 (cy k K 2 s θ η C _ X (Transfer.Global.unit_power 0) x).1).1
  rw [((b X).2 x).1, orbit] at this
  exact (one_mul _).symm.trans this.symm

theorem forms {G : Type} [Group G] {n : Fin 1 → ℕ} (ψ : G →* ComplexLGroup k (fun _ => K) n) {r : _ →* GL (Fin m) ℂ} (h : IsAsai r 0 ε) {y : G} (hy : ((ψ y).right : GQ) ∉ Gal K) :
    (∃ w ≠ 0, ∀ g, w ᵥ* (r (ψ g)).val = w) ↔ ∃ J ≠ 0, (∀ g, ((ψ g).right : GQ) ∈ Gal K → ((ψ g).left 0 (1 : Gal k)).valᵀ * J * ((ψ (y * g * y⁻¹)).left 0 (1 : Gal k)).val = J) ∧
      Jᵀ = (ε : ℤ) • (J * ((ψ (y * y)).left 0 (1 : Gal k)).val) := by
  obtain ⟨ne, all, act⟩ := points C
  obtain ⟨e, h⟩ := h
  obtain ⟨Φ, z, F⟩ := form ne all e
  have mul (g g' t) : (ψ (g * g')).left 0 t = (ψ g).left 0 t * (ψ g').left 0 ((ψ g).right⁻¹ • t) := by
    rw [map_mul]
    rfl
  have key (w J) (j : Φ w = J * ((ψ y).left 0 (1 : Gal k)).val) : (w ≠ 0 ∧ ∀ g, w ᵥ* (r (ψ g)).val = w) ↔ J ≠ 0 ∧
      (∀ g, ((ψ g).right : GQ) ∈ Gal K → ((ψ g).left 0 (1 : Gal k)).valᵀ * J * ((ψ (y * g * y⁻¹)).left 0 (1 : Gal k)).val = J) ∧
      Jᵀ = (ε : ℤ) • (J * ((ψ (y * y)).left 0 (1 : Gal k)).val) := by
    refine and_congr (by rw [Ne, ← Φ.apply_eq_iff_eq, z, j, Units.mul_left_eq_zero]) (Iff.trans (b := (∀ g, ((ψ g).right : GQ) ∈ Gal K → w ᵥ* (r (ψ g)).val = w) ∧ w ᵥ* (r (ψ y)).val = w)
      ⟨fun a => ⟨fun g _ => a g, a y⟩, fun a g => by_cases (a.1 g) fun j => ?_⟩ (and_congr (forall₂_congr fun g a => ?_) ?_))
    · rw [← mul_inv_cancel_left y g, map_mul, map_mul, Units.val_mul, ← vecMul_vecMul, a.2]
      refine a.1 _ ?_
      rw [map_mul, map_inv]
      exact ((index C).2 (ψ y).right⁻¹ _).2 (iff_of_false (fun i => hy (inv_mem_iff.1 i)) j)
    · have c : ((ψ (y * g * y⁻¹)).right : GQ) ∈ Gal K := by
        rw [map_mul, map_mul, map_inv]
        exact (Transfer.Desc.galOver C).2 _ (ψ y).right.2 _ a
      have q := mul (y * g * y⁻¹) y (1 : Gal k)
      rw [inv_mul_cancel_right, mul, (act _).1 c, ((act _).2 hy).1] at q
      rw [← Φ.apply_eq_iff_eq, (F _ ((ψ g).left 0 (1 : Gal k)).val ((ψ g).left 0 (gen C)).val 1 w).1 fun p q => by rw [h, ite_eq_left a, two ne all, (act _).1 a, (act _).1 a],
        one_smul, j, mul_assoc, mul_assoc, ← Units.val_mul, q, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_left_inj]
    · rw [← Φ.apply_eq_iff_eq, ← transpose_inj, (F _ ((ψ y).left 0 (1 : Gal k)).val ((ψ y).left 0 (gen C)).val (ε : ℤ) w).2 fun p q => by
        rw [h, ite_eq_right hy, two ne all, ((act _).2 hy).1, ((act _).2 hy).2],
        j, mul, ((act _).2 hy).1, transpose_mul, mul_assoc, ← mul_smul_comm, ((isUnit_transpose _).2 (Units.isUnit _)).mul_right_inj, Int.cast_smul_eq_zsmul, mul_assoc, Units.val_mul, eq_comm]
  exact ⟨fun ⟨w, a⟩ => ⟨_, (key w _ (Units.inv_mul_cancel_right _ _).symm).1 a⟩, fun ⟨J, a⟩ => ⟨_, (key _ J (Φ.apply_symm_apply _)).2 a⟩⟩

variable (T : Transfers) (L : ComplexLifts) (A : Algebraic) (R : Representations) {B Z : Isob K} {Y Y' : Isob k} (u : AutomorphicTensorProduct.Unit B) (h : IsAsaiLift k ε B 0 Y)
include L A R u h

theorem unit : AutomorphicTensorProduct.Unit Y := let ⟨_, _, _, _, _, y⟩ := lift L A R C.le u h; y.1

include T

theorem character (P : Ideal (𝓞 Qb)) (c) (g) (hg : g ∈ WW k P) :
    finiteParameterCharacter Y P g c = if g ∈ Gal K then finiteParameterCharacter B P g c * finiteParameterCharacter B (s⁻¹ • P) (s⁻¹ * g * s) c else (ε : ℤ) * finiteParameterCharacter B P (g * g) (c * c) := by
  by_cases hP : P.IsMaximal
  swap
  · simp only [Tr.finiteParameterCharacter_of_not_isMaximal _ hP, zero_mul, mul_zero, ite_self]
  obtain ⟨ne, all, act⟩ := points C
  obtain ⟨m, r, r₀, a, ⟨ct, M, f⟩, y⟩ := lift L A R C.le u h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨D, hD⟩, H⟩ := id T
  have b := Pairs.base hD
  have cp := (localGlobal.2 D hD).1
  obtain ⟨-, ⟨φ, hφ⟩, -, H⟩ := ((H D hD).2 k).2 1 (fun _ => K) (fun _ => B) fun _ => ⟨C.le, u⟩
  obtain ⟨ρ, i, e⟩ := FunctorialityConsequences.isRep b k _ (Transfer.Global.comp_cont b hφ ct)
  obtain ⟨l, hl⟩ := ((L k 1 (fun _ => K) (fun _ => B) fun _ => ⟨C.le, u⟩).2.1.fin P hP).1
  have t := Transfer.Global.character b cp hφ (GlobalCorrespondence₂.attached_of_compatible b cp y.1 i ((((H m r₀ ct).2 Y y).2.2.1 φ hφ).1 ρ e).2) e hP hl (⟨g, hg⟩, c)
  obtain ⟨t₁, t₂⟩ := (((R k 1 (fun _ => K) (fun _ => C.le) _ 0).2.2 m r).2 ε a).2.2.2 (compact (l (⟨g, hg⟩, c)))
  rw [f, Units.val_mul, Units.val_mul, trace_units_conj] at t₁ t₂
  have one (x : WW k P × SU2) (j : (x.1 : GQ) ∈ Gal K) := (hl x).2 0 1 (by rwa [OneMemClass.coe_one, inv_one, one_mul, mul_one])
  simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] at one
  have q : ((l (⟨g, hg⟩, c)).right : GQ) = g := (hl _).1
  have gk : g ∈ Gal k := q.subst (motive := (· ∈ Gal k)) (l (⟨g, hg⟩, c)).right.2
  refine t.symm.trans ?_
  split_ifs with j
  · refine (t₁ fun x => smul_eq_iff_eq_inv_smul _ |>.2 ((act _).1 (q.symm ▸ j) x).symm).trans ((two ne all _).trans (congrArg₂ (· * ·) (one _ j) ((hl _).2 0 (gen C) ?_)))
    exact (mem_iff C ⟨g, gk⟩ (gen C) (gen C)).2 (iff_of_false (fun x => (index C).1 (x.2 j)) (index C).1)
  · refine (t₂ (degree C T) (q.symm ▸ j)).trans (congrArg (_ * ·) ?_)
    rw [← map_mul, ← map_mul]
    exact one _ (((index C).2 ⟨g, gk⟩ ⟨g, gk⟩).2 .rfl)

theorem baseChange (p : IsProduct B (cjI θ B) Z) : Transfer.IsBaseChange C.le Y Z := by
  obtain ⟨-, -, bc, -, -, -, -, -, -, -, -, -, G, -⟩ := id T
  obtain ⟨X, x, -⟩ := (bc k K C.le Y).1
  refine (eq_of_recF (.of_forall fun w => Transfer.Finite.ext_circle fun t n g hg => ?_) : X = Z) ▸ x
  obtain ⟨c, d⟩ := exists_diag n
  have hP := (ptV K w).max
  obtain ⟨gk, gK⟩ := (Ind.mem_sub C.le hP g).1 hg
  have z := Transfer.Z_cjI (B := B) θ (a := s⁻¹) (fun a => (C.res a).trans (s.eq_symm_apply.2 (CharactersWithLocalConditions.mem_Gal.1 (((index C).2 (gen C) (gen C)).2 .rfl) a a.2))) w t hg
  rw [inv_inv] at z
  refine (CM.Z_eq_Tg_at_base_prime (fun w => finiteParameter (ptV K w) X) t w g).trans ((Transfer.Tg_recF_restrict_eq x t hP gK).trans
    ((Transfer.Finite.trF_eq_Tg (Transfer.tempered G (unit C L A R u h)) n d hP g).symm.trans ((character C T L A R u h _ c g gk).trans ((ite_eq_left gK).trans ?_))))
  refine .trans ?_ ((congrArg (WeilDeligneTheory.Z _ · t g) (p.fin w)).trans (z_tenP weil _ _ _ t g)).symm
  exact congrArg₂ (· * ·) ((Transfer.Finite.trF_eq_Tg (Transfer.tempered G u) n d hP g).trans (CM.Z_eq_Tg_at_base_prime (fun w => finiteParameter (ptV K w) B) t w g).symm)
    ((Transfer.Finite.trF_eq_Tg (Transfer.tempered G u) n d (WeilDeligneTheory.max_smul _ hP) _).trans z.symm)

theorem twist (h' : IsAsaiLift k (-ε) B 0 Y') : Y' = twI η Y := by
  have G := T.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ, hχ, art⟩ := C.eta
  refine eq_of_recF (.of_forall fun v => Transfer.Finite.ext_circle fun t n g hg => ?_)
  obtain ⟨c, d⟩ := exists_diag n
  lift g to Gal k using ((weil.le _).2 hg).2
  have z := Transfer.Z_tw (A := Y) (cont_fin (N := K) inferInstance fun g => (hχ g).2) art 1 v t g hg
  rw [pow_one', pow_one] at z
  have e {ε Y} (h : IsAsaiLift k ε B 0 Y) := (CM.Z_eq_Tg_at_base_prime (fun v => finiteParameter (ptV k v) Y) t v g).trans
    ((Transfer.Finite.trF_eq_Tg (Transfer.tempered G (unit C L A R u h)) n d (ptV k v).max g).symm.trans (character C T L A R u h _ c g hg))
  refine (e h').trans (.trans ?_ (z.trans (congrArg (· * _) (e h))).symm)
  split_ifs with j
  · rw [(hχ g).2 j, Units.val_one, mul_one]
  · have := congrArg Units.val ((map_mul χ g g).symm.trans ((hχ _).2 (((index C).2 g g).2 .rfl)))
    rw [(mul_self_eq_one_iff.1 this).resolve_left fun i => j ((hχ g).1 (Units.ext i)), Units.val_neg, Int.cast_neg]
    ring

theorem sign (c : B.card = 1) {D : Datum} (hD : D.IsLanglands) {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n} {y : D.Z} (i : D.IsRep (inc K) ρ) (cρ : Compatible B D ρ) (hy : D.gal y = s) :
    0 ∈ poles Y ↔ HasSign D K ρ y ε := by
  obtain ⟨m, r, r₀, a, ⟨ct, M, f⟩, l⟩ := lift L A R C.le u h
  have b := Pairs.base hD
  have cp := (localGlobal.2 D hD).1
  have hf : ∀ _ : Fin 1, k ≤ K ∧ AutomorphicTensorProduct.Unit B := fun _ => ⟨C.le, u⟩
  obtain ⟨-, ⟨φ, hφ⟩, -, H⟩ := ((T.2.2.2.2.2.2.2.2.2.2.2.2.2 D hD).2 k).2 1 (fun _ => K) (fun _ => B) hf
  have aρ := GlobalCorrespondence₂.attached_of_compatible b cp u i cρ
  have ir := (GlobalCorrespondence₂.irr b aρ).1 c
  obtain rfl := (b.lawsA K).dim _ _ _ aρ
  have bK := ((b.bridge K).2 D).1
  lift y to Transfer.Grp D k using show D.gal y ∈ Gal k from hy ▸ C.mem
  have rt (g) : (((compact.comp φ) g).right : GQ) = D.gal g := hφ.1 g
  have cj (g : D.Z) (j : D.gal g ∈ Gal K) : D.gal (y * g * (y : D.Z)⁻¹) ∈ Gal K := by
    rw [map_mul, map_mul, map_inv]
    exact (Transfer.Desc.galOver C).2 _ y.2 _ j
  have sq : D.gal (y * y) ∈ Gal K := by
    rw [map_mul, hy]
    exact ((index C).2 (gen C) (gen C)).2 .rfl
  have le : (Gal K).comap D.gal ≤ (Gal k).comap D.gal := fun _ j => CharactersWithLocalConditions.Gal_anti C.le j
  let α : Transfer.Grp D K →* Lift.U (AutomorphicTensorProduct.rank B) := MonoidHom.mk' (fun g => (φ ⟨g, le g.2⟩).left 0 (1 : Gal k)) fun g g' => by
    show (φ (⟨g, le g.2⟩ * ⟨g', le g'.2⟩)).left 0 (1 : Gal k) = (φ ⟨g, le g.2⟩).left 0 (1 : Gal k) * (φ ⟨g', le g'.2⟩).left 0 (1 : Gal k)
    rw [map_mul]
    exact congrArg (fun t => (φ ⟨g, le g.2⟩).left 0 (1 : Gal k) * (φ ⟨g', le g'.2⟩).left 0 t) (((points C).2.2 (φ ⟨g, le g.2⟩).right).1 (by rw [hφ.1]; exact g.2) (1 : Gal k))
  obtain ⟨S, aS, eS⟩ := Transfer.Global.entry b cp hf hφ 0
  have tr : trc (Transfer.Global.mat α) = trc (Transfer.Desc.hom b i) := funext fun g => by
    have := eS ⟨g, le g.2⟩ 1 1 (map_one _) (by
      rw [OneMemClass.coe_one, inv_one, one_mul, mul_one]
      exact g.2)
    rw [inv_one, one_mul, mul_one] at this
    exact this.trans (((b.lawsA K).inj _ _ _ _ _ _ aS aρ).1 rfl _ ((bK _).2 g.2))
  obtain ⟨X, x, eX⟩ := Lift.UnitaryBrauerNesbitt.main _ _ _ (Transfer.Global.isU α) (Transfer.Desc.hom_u b i) tr
  obtain ⟨W, w, eW⟩ := Lift.UnitaryBrauerNesbitt.main _ _ _ (Transfer.Desc.hom_u b i) (Transfer.Global.isU α) tr.symm
  rw [← Multiset.count_pos, (((H m r₀ ct).2 Y l).2.2.1 φ hφ).2.2 0 1 ⟨continuous_const, fun _ => norm_one, fun _ _ _ _ _ _ _ => by simp [nrm]⟩,
    fixed (ρ := r₀.comp φ) (R := fun g => r (compact.comp φ g)) fun g => f (φ g), forms C (compact.comp φ) a (y := y) (by rw [rt, hy]; exact (index C).1)]
  simp only [rt]
  refine ⟨fun e => ?_, fun ⟨J, j, p, q⟩ => move (H := fun g : Transfer.Grp D k => D.gal g ∈ Gal K) (f := fun g => ρ g) (f' := fun g => ((φ g).left 0 (1 : Gal k)).val)
    (c := fun g => y * g * y⁻¹) (q := y * y) (IsUnit.of_mul_eq_one _ w) (fun g j => eW ⟨g, j⟩) (fun g => cj g) sq
    ⟨J, ?_, fun g j => p g ((bK _).2 j), q⟩⟩
  · obtain ⟨J, j, p, q⟩ := move (H := fun g : Transfer.Grp D k => D.gal g ∈ Gal K) (f := fun g => ((φ g).left 0 (1 : Gal k)).val) (f' := fun g => ρ g)
      (c := fun g => y * g * y⁻¹) (q := y * y) (IsUnit.of_mul_eq_one _ x) (fun g j => eX ⟨g, j⟩) (fun g => cj g) sq e
    have p' (g) (j : D.H (inc K) g) : (ρ g)ᵀ * J * ρ (y * g * (y : D.Z)⁻¹) = J := p ⟨g, le ((bK g).1 j)⟩ ((bK g).1 j)
    refine ⟨J, isUnit ir j fun g j => ⟨(ρ (y * g * (y : D.Z)⁻¹))ᴴ, ?_⟩, p', q⟩
    nth_rw 2 [← p' g j]
    rw [mul_assoc, mul_eq_one_comm.1 (i.unitary _ ((bK _).2 (cj g ((bK g).1 j)))), mul_one]
  · have : Nonempty (Fin (AutomorphicTensorProduct.rank B)) := ⟨⟨0, ir.1⟩⟩
    exact j.ne_zero

end Quadratic
open Quadratic

theorem asai (T : Transfers) (L : ComplexLifts) (P : Products) (Q : PolesOfProducts) (A : Algebraic) (R : Representations) : AsaiLifts := fun k K _ _ s θ η C => by
  refine ⟨degree C T, fun B Z Y u p h => ?_⟩
  obtain ⟨-, -, bc, -, ind, -, -, -, -, cy, -, -, G, -⟩ := id T
  have uY (ε) := unit C L A R u (h ε)
  have tw := Quadratic.twist C T L A R u (h 1) (h (-1))
  have b (ε) := Quadratic.baseChange C T L A R u (h ε) p
  have uZ := (((bc k K C.le _).2 Z).2 (b 1)).2 (uY 1)
  have i := (cy k K 2 s θ η C _ Z (uY 1) (b 1)).1
  rw [orbit, ← tw] at i
  obtain ⟨i₁, -, i₂, -, i₃⟩ := ind k K C.le _ _ i
  have po : poles Z = poles (Y 1) + poles (Y (-1)) := (i₃ uZ).1.symm.trans (Multiset.add_bind ..)
  refine ⟨tw, b, i, fun v z => ?_, ?_, ?_, po, fun ε => Quadratic.character C T L A R u (h ε), fun π e => ⟨fun τ => ?_, fun D hD n ρ y ε => sign C T L A R u (h ε) (e ▸ rfl) hD⟩⟩
  · rw [← localLFactorInv_add_eq_mul, ((i₁ v).2 z).1]
    exact Finset.prod_congr rfl fun w _ => congrArg (ParameterLFactorInv · z) (p.fin w).symm
  · rw [← linvInf_add, i₂]
    funext z
    simp only [pairArchimedeanLFactorInv, inverseArchimedeanLFactor, p.real, p.complex]
  · rw [← (i₃ uZ).2.2.1]
    exact epsilon_add ((ofInterface G).2.rootNumber k _ (uY _)).1 ((ofInterface G).2.rootNumber k _ (uY _)).1
  · subst e
    have c := BaseChangeAndInduction.CuspFormLocalComponents₂.isConj_galoisConj (π.f.cj θ) θ⁻¹
    rw [BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, mul_inv_cancel, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one] at c
    rw [← Multiset.count_add, ← po, (Q K _ _ u (Pairs.unit (π := AutomorphicTensorProduct.cf (π.f.cj θ) π.2) (Transfer.Cosets.unitary c (u π (Multiset.mem_singleton_self π))))).2 Z uZ
      ((((P K _).1 _).2 Z).1.1 p), Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_singleton]
    exact if_congr (eq_comm.trans Multiset.singleton_inj.symm) rfl rfl

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
