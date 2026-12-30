import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.Families
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisIsomorphismOfPairs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model LiftsAlongModels
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
namespace SquareLifts

variable {k : Fld} [NumberField k] {n m : ℕ} {A Y : Isob k}

theorem lifts : FunctorialOperations.AlgebraicLifts := exactLifts.2.2.2.2.2.1

theorem algebraic_one : FunctorialOperations.IsAlgebraic (1 : GL (Fin n) ℂ →* GL (Fin m) ℂ) := fun _ _ => SatoTateMaximalCompact.ZariskiClosure.const_mem _

theorem lift_one (one : m = 1) (rk : AutomorphicTensorProduct.rank A = n) (y : FunctorialOperations.IsLift (1 : GL (Fin n) ℂ →* GL (Fin m) ℂ) A Y) : Y = {normPower k 0} := by
  subst one
  have l := (lifts k n 1 1 A algebraic_one rk).2.2.2
  refine l.1.unique y ((l.2 _).1.2 (.of_forall fun v g _ => ?_))
  refine .trans ?_ ((Multiset.singleton_bind _ _).trans (LFunctionPoles.sat_normPower LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.glob 0 v).2).symm
  rw [neg_zero, cpow_zero, MonoidHom.one_apply, Units.val_one, charpoly_one, Fintype.card_fin, pow_one]
  exact Polynomial.roots_X_sub_C 1

theorem degree {e : ℤˣ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} (h : LGroupGaloisRepresentations.IsSquare e r) : FunctorialOperations.HasDegree r (2 : ℕ) := by
  by_cases c : e = 1
  · exact ((FunctorialOperations.examples n 2).1.2 m r ((if_pos c).mp h)).2.2
  · exact ((FunctorialOperations.examples n 2).2.1.2 m r ((if_neg c).mp h)).2.2

theorem pole_iff (z : ℂ) : 0 ∈ poles A ↔ normPower k z ∈ A.map (normTwist z) := by
  rw [← Multiset.count_pos, LFunctionPoles.count_poles, Multiset.count_pos, ofReal_zero, zero_mul, neg_zero, Multiset.mem_map]
  refine ⟨fun c => ⟨_, c, congrArg _ (LFunctionPoles.twist_zero _)⟩, fun ⟨π, c, e⟩ => ?_⟩
  have := (LFunctionPoles.twist_eq_iff z _ _).1 e.symm
  rw [normPower, LFunctionPoles.twist_twist, add_neg_cancel] at this
  exact (congrArg (· ∈ A) this).mpr c

theorem untwist (x : ℝ) : (A.map (normTwist (-x : ℝ))).map (normTwist x) = A := by
  refine (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun π _ => (LFunctionPoles.twist_twist _ _ π).trans ?_).trans (Multiset.map_id' A))
  rw [ofReal_neg, neg_add_cancel, LFunctionPoles.twist_zero]

theorem exponent {x y : ℝ} (h : Exponents A {x}) (c : normPower k y ∈ A) : x = y := by
  obtain ⟨_, rfl, u⟩ := h _ c
  refine (sub_eq_zero.1 (CyclicBaseChange.ExponentSymmetry.x_zero LocalLanglandsTheory.compatibilityPrerequisites_holds.inn _ one_pos (LFunctionPoles.one_unitary (k := k)) _ ?_)).symm
  rw [sub_eq_add_neg, ofReal_add, ← BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add]
  exact u

end SquareLifts
open SquareLifts

theorem a_squares : A_models → A_operations → A_lifts → A_squares := fun M _ Li a ε rec L F _ _ n ψ I => by
  replace M := M a ε rec L F
  have S := lGroups.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨k, _, σ, A, h, ex⟩ := model L I
  have rk := has_rank L h
  have sum {ι : Type} [Fintype ι] {d : ι → ℕ} {φ : ∀ i, Fam F (d i)} {B : ι → Isob k} (b : ∀ i, Has σ (φ i) (B i)) {l} (Z : Fam F l) : Has σ Z (∑ i, B i) ↔ IsSum φ Z :=
    ⟨fun z => ((M k σ l Z _ z).sum ι d φ B b).1.2 rfl, ((M k σ n ψ A h).sum ι d φ B b).2 l Z⟩
  refine ⟨fun m r Y pos ad y => ?_, fun m r Y y => ?_⟩
  · have alg := ((FunctorialOperations.examples n 0).2.2.2 _ r ad).2.1
    obtain ⟨X, x, y⟩ := ((M k σ n ψ A h).lift _ r _ alg).1 y
    obtain ⟨p, q⟩ := (S k n A rk).1 _ r X pos ad y
    refine ⟨fun ψ' Z one u d => ?_, fun T u t => ?_⟩
    · obtain ⟨U, u, u'⟩ := ((M k σ n ψ A h).lift _ 1 _ algebraic_one).1 u
      obtain rfl := lift_one one rk u'
      rw [tensor_has L h ((dual_iff L h ψ').1 d) p, ← sum (B := fun b => cond b X {normPower k 0}) (Bool.rec u x), Fintype.sum_bool, add_comm]
      rfl
    · replace u := (isobaric_zero L h).1 u
      rw [cuspidal_iff L h, and_iff_left u, q u, ((M k σ _ _ X x).poles T ((((lifts k n _ r A alg rk).2.2.2.2 X).2 y).2 u).1).1 t]
  have alg (e) := (LGroupGaloisRepresentations.SymmetricExteriorSquares.square (y e).1).1
  have down {k : Fld} [NumberField k] {σ : k ≃+* F} {A} (h : Has σ ψ A) : ∃ B : ℤˣ → Isob k, (∀ e, Has σ (Y e) (B e)) ∧ (∀ e, LGroupGaloisRepresentations.IsSquare e (r e) ∧ FunctorialOperations.IsLift (r e) A (B e)) ∧
      (AutomorphicTensorProduct.Unit A → ∀ T : ℤˣ → Multiset ℝ, (∀ e, HasPoles ε (Y e) (T e)) → ∀ e, T e = poles (B e)) := by
    choose B b b' using fun e => ((M k σ n ψ A h).lift _ (r e) _ (alg e)).1 (y e).2
    exact ⟨B, b, fun e => ⟨(y e).1, b' e⟩, fun u T t e => ((M k σ _ _ _ (b e)).poles _ ((((lifts k n _ _ A (alg e) (has_rank L h)).2.2.2.2 _).2 (b' e)).2 u).1).1 (t e)⟩
  obtain ⟨B, b, b', po⟩ := down h
  obtain ⟨p, -, -, -, q⟩ := (S k n A rk).2 m r B b'
  refine ⟨fun Z => ?_, fun π c rc => ?_⟩
  · rw [tensor_has L h h p, ← sum b, UnitsInt.univ, Finset.sum_pair (by decide)]
  obtain ⟨π₀, ca, -⟩ := ((forms L σ).bijection n).2 π c
  have o := (forms L σ).cuspidal n c.1 π₀ π ca
  obtain rfl := has_unique h ((o.parameters ψ).1 rc)
  obtain ⟨q, q'⟩ := q _ rfl
  refine ⟨fun T u t => ?_, fun ℓ _ ι ρ j e co => ?_⟩
  · have cu : ψ.Cuspidal rec := ⟨π, c, u, rc⟩
    have un := ((cuspidal_iff L h).1 cu).2
    refine ⟨fun τ => ?_, po un T t _ ▸ (q (o.unitary.1 u)).2.1, fun k _ σ A D φ e h hD i co => ?_⟩
    · have i : ψ.IsIsobaricSum rec (fun _ : Fin 1 => π) 0 := ⟨((forms L σ).sums 1 _ (fun _ => c.1) (fun _ => π₀) _ n ψ fun _ => ca).2 (by rwa [Fin.sum_univ_one]),
        fun _ => (o.exponent 0).2 (by rw [neg_zero, ofReal_zero, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]; exact o.unitary.1 u)⟩
      have r := (((products k _).1 _).2 _).2 p
      obtain ⟨Z, z⟩ := exists_has L σ (r.1.trans (congrArg₂ (· * ·) rk rk))
      obtain ⟨-, T', R, ct⟩ := (((models.2.2.2.2 a ε rec L).2 F).2.2.1 n 1 _ _ ψ one_pos i).2 n 1 _ _ ψ Z one_pos i ((tensor_has L h h p Z).2 z)
      obtain rfl := (((globals L z).1 (r.2 un un)).2.2 (Nat.mul_pos c.1 c.1) T').1 R.1
      rw [po un T t, po un T t, ← Multiset.count_add]
      refine ((congrArg (Multiset.count τ) (Multiset.add_bind ..).symm).trans (ct τ)).trans ?_
      by_cases g : CompletedLFunctionResults.Contra π π τ <;> simp [g]
    · obtain ⟨one, un⟩ := (cuspidal_iff L h).1 cu
      obtain ⟨π₁, rfl⟩ := Multiset.card_eq_one.1 one
      obtain ⟨B, -, b', po⟩ := down h
      rw [po un T t]
      exact ((((S k n _ (has_rank L h)).2 m r B b').2.2.2.2 π₁ rfl).1 (un _ (Multiset.mem_singleton_self _))).2.2 D hD φ e i co
  · obtain ⟨⟨θ, t⟩, ⟨i⟩, -⟩ := (modelsAdic.2 a ε rec L F ℓ n ι).models k σ
    have tate (g) : tateCharacter F ℓ j (θ g) = tateCharacter k ℓ j g :=
      congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u ^ (-j)) (MainClauses.ArithmeticGeometry.Field.Galois.Along.cyclotomic (σ := σ) t g)
    refine .trans ?_ ((q' i ℓ ι _ j e (((M k σ n ψ _ h).galois ℓ ι ρ θ i t).1 co)).trans (exists_congr fun J => and_congr_right' (and_congr_right'
      (θ.surjective.forall.trans (forall_congr' fun g => by rw [tate]; rfl)).symm)))
    rw [← ofReal_intCast, ← ofReal_neg]
    refine ⟨fun ⟨Y₀, T, u, w, z, o⟩ => ?_, fun o => ?_⟩
    · obtain ⟨U, v, -⟩ := has_of L σ u
      rw [has_unique (b e) (((M k σ _ Y₀ U v).twist _ _).1 w), ← pole_iff, ← ((M k σ _ Y₀ U v).poles T ((isobaric_zero L v).1 u)).1 z]
      exact o
    · obtain ⟨x, -, u⟩ := ex _ (Multiset.mem_singleton_self _)
      have w := (isobaric_iff L (b e) _).1 (((((Li a ε rec L F n _ (r e) ψ (alg e) I).2.2 (Y e)).2 (y e).2).2.1 x _ (degree (y e).1)).1
        ((isobaric_iff L h _).2 fun _ g => ⟨x, rfl, Multiset.mem_singleton.1 g ▸ u⟩))
      rw [exponent w o, exponents_one] at w
      obtain ⟨Y₀, v⟩ := exists_has L σ ((FunctorialOperations.rank_twist _ (-(-j : ℝ) : ℝ)).trans (has_rank L (b e)))
      exact ⟨Y₀, _, (isobaric_zero L v).2 w, ((M k σ _ Y₀ _ v).twist _ _).2 ((untwist (A := B e) (-j)).symm ▸ b e), ((M k σ _ Y₀ _ v).poles _ w).2 rfl,
        (pole_iff (-j : ℝ)).2 (by rwa [untwist])⟩

end SectionsAndComplements.Close.FunctorialLifts
