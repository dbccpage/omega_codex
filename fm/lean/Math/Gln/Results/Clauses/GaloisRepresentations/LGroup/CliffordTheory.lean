import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentStatement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.GaloisCompatibility
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters
import Gln.Results.Clauses.AutomorphicForms.Transfer.FormalProperties
import Gln.Results.Clauses.AutomorphicForms.Transfer.GaloisExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory Transfer
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI cf)
open BaseChangeAndInduction (cjI)
open FunctorialOperations (IsProduct)
namespace CliffordTheory

theorem count_fixed {α : Type} {f : α → α} {s : Multiset α} (e : s.map f = s) {a : α} (m : a ∈ s) : s.count (f a) = s.count a := by
  have i : Set.InjOn f s.toFinset := Finset.injOn_of_card_image_eq (by rw [← Multiset.toFinset_map, e])
  conv_lhs => rw [← e]
  exact Multiset.count_map_eq_count f s (fun x hx y hy => i (Multiset.mem_toFinset.2 hx) (Multiset.mem_toFinset.2 hy)) a m

theorem split {α β : Type} (p : α → Multiset β) (s : Multiset α) (a : α) : s.bind p = s.count a • p a + (s.filter (· ≠ a)).bind p := by
  have e : s = s.count a • {a} + s.filter (· ≠ a) := Multiset.ext.2 fun x => by
    rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, Multiset.count_filter]
    by_cases j : x = a <;> simp [j]
  have n (c : ℕ) : (c • ({a} : Multiset α)).bind p = c • p a := by
    induction c with
    | zero => simp
    | succ c ih => rw [succ_nsmul, succ_nsmul, Multiset.add_bind, ih, Multiset.singleton_bind]
  conv_lhs => rw [e, Multiset.add_bind, n]

variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A A' : Isob k} {B B' : Isob K} {τ : CF k} {π : CF K}

theorem rank_one (τ : CF k) : AutomorphicTensorProduct.rank {τ} = τ.rk := by simp [AutomorphicTensorProduct.rank]
theorem rank_smul (n : ℕ) (τ : CF k) : AutomorphicTensorProduct.rank (n • {τ}) = n * τ.rk := by simp [AutomorphicTensorProduct.rank, Multiset.nsmul_singleton]

theorem single_of_rank (m : τ ∈ A) (r : AutomorphicTensorProduct.rank A ≤ τ.rk) : A = {τ} := by
  obtain ⟨X, rfl⟩ := Multiset.exists_cons_of_mem m
  obtain rfl : X = 0 := by_contra fun n => by
    have := GlobalCorrespondence₂.rank_pos.2 n
    simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at r this
    omega
  rfl

theorem twist_inj (z : ℂ) : Function.Injective (normTwist (k := k) z) := fun a b e =>
  ((LFunctionPoles.twist_eq_iff z _ a).1 rfl).symm.trans ((LFunctionPoles.twist_eq_iff z _ b).1 e)

theorem bind (R : Isob k → Isob K → Prop) (z : R 0 0) (add : ∀ A A' B B', R A B → R A' B' → R (A + A') (B + B')) {p : CF k → Isob K} (r : ∀ τ, R {τ} (p τ)) (A) :
    R A (A.bind p) := by
  induction A using Multiset.induction_on with
  | empty => exact z
  | cons τ A ih => exact Multiset.cons_bind τ A p ▸ add _ _ _ _ (r τ) ih

theorem sat_one (v) : AutomorphicTensorProduct.satI {normPower k 0} v = {1} :=
  (Multiset.singleton_bind ..).trans ((LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob 0 v).2.trans (by rw [neg_zero, cpow_zero]))

theorem mul_one (pr : FunctorialOperations.Products) (A : Isob k) : IsProduct A {normPower k 0} A :=
  (((pr k A).1 _).2 A).1.2 (Eventually.of_forall fun v => by
    rw [sat_one, AutomorphicTensorProduct.tens]
    simp only [Multiset.map_singleton, _root_.mul_one]
    exact ((Multiset.bind_singleton ..).trans (Multiset.map_id' _)).symm)

theorem exists_unitary (τ : CF k) : ∃ (x : ℝ) (τ₀ : CF k), τ₀.f.Unitary ∧ τ = normTwist x τ₀ :=
  let ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary τ.2 τ.f
  ⟨x, cf π₀ τ.2, u, congrArg (cf · τ.2) e⟩

variable (T : Transfers)
include T

theorem bc : Transfer.BaseChange := T.2.2.1
theorem ai : Transfer.Induction := T.2.2.2.1

theorem unitary (a : IsBaseChange h {τ} B) (m : π ∈ B) (u : π.f.Unitary) : τ.f.Unitary := by
  obtain ⟨x, τ₀, u₀, rfl⟩ := exists_unitary τ
  obtain ⟨X, b, -⟩ := (bc T k K h {τ₀}).1
  obtain rfl := (bc T k K h _).1.unique (b.twist x) a
  obtain ⟨π₀, m₀, rfl⟩ := Multiset.mem_map.1 m
  rw [CyclicBaseChange.ExponentSymmetry.x_zero compatibilityPrerequisites_holds.inn π₀.f π₀.2 ((((bc T k K h _).2 X).2 b).2 (Pairs.unit u₀) π₀ m₀) x u, ofReal_zero, LFunctionPoles.twist_zero]
  exact u₀

theorem frobenius (a : IsBaseChange h {τ} B) (b : IsInduction h {π} A) : B.count π = A.count τ := by
  obtain ⟨x, π₀, u, e⟩ := exists_unitary π
  have a' := a.twist (-x)
  have b' := b.twist (-x)
  rw [← Multiset.count_map_eq_count' _ B (twist_inj (-x : ℝ)), ← Multiset.count_map_eq_count' _ A (twist_inj (-x : ℝ))]
  rw [Multiset.map_singleton] at a' b'
  have e' : normTwist (-x : ℝ) π = π₀ := by
    rw [ofReal_neg]
    exact (LFunctionPoles.twist_eq_iff _ _ _).1 e
  rw [e'] at b' ⊢
  by_cases u' : (normTwist (-x : ℝ) τ).f.Unitary
  · exact (ipI_singleton_right₂ ..).symm.trans (((T.2.2.2.2.2.1 k K h _ _ _ _ a' b').2 (Pairs.unit u') (Pairs.unit u)).2.2.symm.trans (ipI_singleton_left ..))
  · rw [Multiset.count_eq_zero.2 fun m => u' (unitary T a' m u), Multiset.count_eq_zero.2 fun m => u' ((((ai T k K h _).2 _).2 b').2 (Pairs.unit u) _ m)]

theorem proj (a : IsBaseChange h A B') (b : IsInduction h B A') {Y Z} (y : IsProduct B' B Y) (z : IsProduct A A' Z) : IsInduction h Y Z :=
  ((ai T k K h Y).2 Z).1.2 ((s_fin k K h Z Y).2.2.2.1 fun v => by rw [z.fin, projection a b, funext y.fin])

theorem mackey (N : GalOver k K) (b : IsInduction h B A) : IsBaseChange h A (∑ σ ∈ aut h, cjI σ.toRingEquiv B) := by
  have lift (σ : K ≃ₐ[ℚ] K) : ∃ a : GQ, ∀ x, (σ x : Qb) = a x := ⟨σ.liftNormal Qb, fun x => (σ.liftNormal_commutes Qb x).symm⟩
  choose a ha using lift
  have R : Reps (Gal k) (Gal K) fun σ : aut h => (a σ)⁻¹ := by
    refine ⟨fun σ => inv_mem (mem_gal.2 fun x m => (ha σ (incl h ⟨x, m⟩)).symm.trans (congrArg Subtype.val ((Finset.mem_filter.1 σ.2).2 ⟨x, m⟩))), fun g hg => ?_, fun σ τ e => ?_⟩
    · refine ⟨⟨AlgEquiv.ofRingEquiv (f := (tr_of N (inv_mem hg)).e) fun q => by simp, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x =>
        Subtype.ext (mem_gal.1 (inv_mem hg) x x.2)⟩⟩, mem_gal.2 fun x m => ?_⟩
      rw [inv_inv]
      exact (ha _ ⟨g x, (tr_of N hg).mem m⟩).symm.trans (g.symm_apply_apply x)
    · refine Subtype.ext (AlgEquiv.ext fun x => Subtype.ext ?_)
      have := mem_gal.1 e _ (τ.1 x).2
      rw [inv_inv, AlgEquiv.mul_apply] at this
      rw [← this, ha, ha]
      exact congrArg _ ((a τ).symm_apply_apply _).symm
  refine ((bc T k K h A).2 _).1.2 ((s_fin k K h A _).2.2.1 fun v w o => GaloisRepresentationBasics.Z_ext fun t g hg => ?_)
  have O := CM.liesOver_point_of_placeLiesOver o
  refine .trans ?_ ((Z_res weil O _ t g).trans (restrictConjCharacter_of_mem hg)).symm
  rw [Z_sum, b.fin, CM.Z_indFin h _ t v (R.mul_left (inv_mem O.mem)), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun σ _ => (Z_cjI _ (ha σ) w t hg).trans (congrArg₂ _ ?_ (by group))
  rw [O.eq, _root_.mul_inv_rev, inv_inv, inv_inv, mul_smul]

theorem invariant (a : IsBaseChange h A B) : ∀ σ ∈ aut h, cjI σ.toRingEquiv B = B := (T.2.2.2.2.2.2.2.2.1 k K h).2.1 A B a

theorem isBaseChange_normPower_zero : IsBaseChange h {normPower k 0} {normPower K 0} :=
  ((bc T k K h _).2 _).1.2 (Eventually.of_forall fun w => by rw [sat_one, sat_one, Multiset.map_singleton, one_pow])

theorem orbit (N : GalOver k K) (a : IsBaseChange h {τ} B) (m : π ∈ B) (O) (hO : O = (aut h).image fun σ => cf (π.f.cj σ.toRingEquiv) π.2) :
    B = B.count π • O.val ∧ B.count π ^ 2 * O.card ≤ k.relfinrank K := by
  obtain ⟨A, b, -⟩ := (ai T k K h {π}).1
  choose p hp using fun τ : CF k => (bc T k K h {τ}).1.exists
  have e := (bc T k K h A).1.unique (mackey T N b) (bind (IsBaseChange h) .zero (fun _ _ _ _ => .add) hp A)
  rw [split p A τ, (bc T k K h _).1.unique (hp τ) a, ← frobenius T a b] at e
  have le : B.count π • B ≤ ∑ σ ∈ aut h, cjI σ.toRingEquiv {π} := e ▸ Multiset.le_add_right ..
  have eq : B = B.count π • O.val := Multiset.ext.2 fun ρ => by
    rw [Multiset.count_nsmul]
    by_cases o : ρ ∈ O
    · rw [Multiset.count_eq_one_of_mem O.nodup o, Nat.mul_one]
      obtain ⟨σ, s, rfl⟩ := Finset.mem_image.1 (hO ▸ o)
      exact count_fixed (invariant T a σ s) m
    · rw [Multiset.count_eq_zero.2 o, Nat.mul_zero, Multiset.count_eq_zero]
      refine fun m' => o ?_
      obtain ⟨σ, s, j⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le le (Multiset.mem_nsmul.2 ⟨Multiset.count_ne_zero.2 m, m'⟩))
      exact hO ▸ Finset.mem_image.2 ⟨σ, s, (Multiset.mem_singleton.1 j).symm⟩
  refine ⟨eq, ?_⟩
  have r := (((bc T k K h _).2 _).2 (mackey T N b)).1.trans (((ai T k K h _).2 _).2 b).1
  have c (σ) : AutomorphicTensorProduct.rank (cjI σ {π}) = π.rk := rank_one (cf (π.f.cj σ) π.2)
  have c' (σ) : (cjI σ {π}).card = 1 := rfl
  simp only [FunctorialOperations.rank_sum, c, rank_one, Finset.sum_const, smul_eq_mul, mul_comm π.rk] at r
  have := Multiset.card_le_card le
  simp only [Multiset.card_sum, c', Finset.sum_const, smul_eq_mul, Nat.mul_one, Multiset.card_nsmul, Nat.eq_of_mul_eq_mul_right π.2 r] at this
  rw [congrArg Multiset.card eq, Multiset.card_nsmul] at this
  rwa [sq, mul_assoc]

theorem above (N : GalOver k K) (t : IsBaseChange h {τ} {π}) {τ' : CF k} (a : IsBaseChange h {τ'} B) (m : π ∈ B) : B = B.count π • {π} ∧ τ'.rk = B.count π * τ.rk := by
  have e : B = B.count π • {π} := (orbit T N a m {π} (Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩,
    Multiset.singleton_inj.1 (AutomorphicTensorProduct.galoisConj_one {π})⟩, fun ρ o => by
      obtain ⟨σ, s, rfl⟩ := Finset.mem_image.1 o
      exact Multiset.singleton_inj.1 (invariant T t σ s)⟩).symm).1
  refine ⟨e, ?_⟩
  rw [← rank_one τ', ← rank_one τ, ← (((bc T k K h _).2 _).2 a).1, ← (((bc T k K h _).2 _).2 t).1, rank_one, ← rank_smul, ← e]

theorem regular (N : GalOver k K) (r : IsInduction h {normPower K 0} A) (ξ : CF k) :
    (IsBaseChange h {ξ} (ξ.rk • {normPower K 0}) ↔ ξ ∈ A) ∧ (ξ ∈ A → A.count ξ = ξ.rk) := by
  obtain ⟨X, x, -⟩ := (bc T k K h {ξ}).1
  have o (m : ξ ∈ A) : X = X.count (normPower K 0) • {normPower K 0} ∧ ξ.rk = X.count (normPower K 0) * 1 :=
    above T N (isBaseChange_normPower_zero T) x (Multiset.count_ne_zero.1 (frobenius T x r ▸ Multiset.count_ne_zero.2 m))
  refine ⟨⟨fun y => Multiset.count_ne_zero.1 ?_, fun m => ?_⟩, fun m => by rw [(o m).2, Nat.mul_one, frobenius T x r]⟩
  · rw [← frobenius T y r, Multiset.count_nsmul, Multiset.count_singleton_self, Nat.mul_one]
    exact ξ.2.ne'
  · rwa [(o m).2, Nat.mul_one, ← (o m).1]

end CliffordTheory
open CliffordTheory

theorem clifford (T : Transfers) (F : Transfer.Formal) (pr : FunctorialOperations.Products) : Clifford := fun k K _ _ h N π => by
  intro O
  obtain ⟨A, b, -⟩ := (ai T k K h {π}).1
  refine ⟨?_, fun τ B A a b => ⟨frobenius T a b, fun m => orbit T N a m O rfl⟩, fun τ t => ?_⟩
  · have d : 0 < k.relfinrank K := by
      have := IntermediateField.finrank_bot_mul_relfinrank h
      exact Nat.pos_of_ne_zero fun j => (Module.finrank_pos (R := ℚ) (M := K)).ne' (by rw [← this, j, mul_zero])
    obtain ⟨τ, m⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1
      ((Nat.mul_pos (GlobalCorrespondence₂.rank_pos.2 (Multiset.singleton_ne_zero π)) d).trans_eq (((ai T k K h _).2 _).2 b).1.symm))
    obtain ⟨B, a, -⟩ := (bc T k K h {τ}).1
    exact ⟨τ, B, a, Multiset.count_ne_zero.1 (frobenius T a b ▸ Multiset.count_ne_zero.2 m)⟩
  obtain ⟨R, r, -⟩ := (ai T k K h {normPower K 0}).1
  choose p hp using fun ξ : CF k => ((pr k {τ}).1 {ξ}).1.exists
  have one (ξ Y) (y : IsProduct {τ} {ξ} Y) : p ξ = Y := ((pr k {τ}).1 {ξ}).1.unique (hp ξ) y
  have rk (ξ) : AutomorphicTensorProduct.rank (p ξ) = ξ.rk * τ.rk := by rw [((((pr k {τ}).1 {ξ}).2 _).2 (hp ξ)).1, CliffordTheory.rank_one, CliffordTheory.rank_one, mul_comm]
  obtain rfl : R.bind p = A := (ai T k K h _).1.unique (proj T t r (CliffordTheory.mul_one pr _) (CliffordTheory.bind (K := k) (IsProduct · {τ}) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (fun _ _ _ _ => .add) (fun ξ => (hp ξ).symm) R).symm) b
  have mem (τ' B) (a : IsBaseChange h {τ'} B) : π ∈ B ↔ ∃ ξ ∈ R, τ' ∈ p ξ := by
    rw [← Multiset.mem_bind, ← Multiset.count_ne_zero, ← Multiset.count_ne_zero, frobenius T a b]
  have key (ξ) (m : ξ ∈ R) (τ') (m' : τ' ∈ p ξ) : p ξ = {τ'} ∧ ∀ ξ' ∈ R, τ' ∈ p ξ' → ξ' = ξ := by
    obtain ⟨B, a, -⟩ := (bc T k K h {τ'}).1
    have e := (above T N t a ((mem τ' B a).2 ⟨ξ, m, m'⟩)).2
    rw [frobenius T a b, CliffordTheory.split p R ξ, (regular T N r ξ).2 m, Multiset.count_add, Multiset.count_nsmul] at e
    have s : p ξ = {τ'} := single_of_rank m' (by
      rw [rk, e]
      exact Nat.mul_le_mul_right _ (le_add_right (Nat.le_mul_of_pos_right _ (Multiset.count_pos.2 m'))))
    refine ⟨s, fun ξ' n n' => by_contra fun ne => ?_⟩
    have := rk ξ
    rw [s, CliffordTheory.rank_one] at this
    rw [s, Multiset.count_singleton_self, Nat.mul_one, this] at e
    exact Multiset.count_ne_zero.2 (Multiset.mem_bind.2 ⟨ξ', Multiset.mem_filter.2 ⟨n, ne⟩, n'⟩) (Nat.left_eq_add.1 (Nat.eq_of_mul_eq_mul_right τ.2 e))
  refine ⟨fun ξ x => ?_, fun τ' B a => ⟨(mem τ' B a).trans ⟨fun ⟨ξ, m, m'⟩ => ?_, fun ⟨ξ, ⟨x, y⟩, _⟩ => ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨τ', m⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1 ((Nat.mul_pos ξ.2 τ.2).trans_eq (rk ξ).symm))
    exact ⟨τ', (key ξ ((regular T N r ξ).1.1 x) τ' m).1 ▸ hp ξ⟩
  · exact ⟨ξ, ⟨(regular T N r ξ).1.2 m, (key ξ m τ' m').1 ▸ hp ξ⟩, fun ξ' x =>
      (key ξ m τ' m').2 ξ' ((regular T N r ξ').1.1 x.1) (one ξ' _ x.2 ▸ Multiset.mem_singleton_self τ')⟩
  · exact ⟨ξ, (regular T N r ξ).1.1 x, one ξ _ y ▸ Multiset.mem_singleton_self τ'⟩
  · rintro rfl
    obtain ⟨ξ, m, m'⟩ := (mem τ' _ a).1 (Multiset.mem_singleton_self π)
    have s := (key ξ m τ' m').1
    have e := (above T N t a (Multiset.mem_singleton_self π)).2
    rw [Multiset.count_singleton_self, ← CliffordTheory.rank_one, ← s, rk] at e
    replace e := Nat.eq_of_mul_eq_mul_right τ.2 e
    obtain ⟨χ, c⟩ := FunctorialOperations.exists_hecke ((CliffordTheory.rank_one ξ).trans e)
    have x := (regular T N r ξ).1.2 m
    rw [e, one_nsmul, c] at x
    exact ⟨χ, x, s.symm.trans (one ξ _ (c ▸ (pr k {τ}).2.1 χ))⟩
  · rintro ⟨χ, x, e⟩
    refine (bc T k K h _).1.unique a ?_
    rw [e]
    exact ((((F k K h _ _ _ _).1 t).2.1 x).2 _ _ ((pr k {τ}).2.1 χ).weak).2 (CliffordTheory.mul_one pr _).weak

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
