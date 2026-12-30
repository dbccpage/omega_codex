import Gln.Results.AllFields.LawsOfLifts.Statement
import Gln.Results.AllFields.BlockLifts.Embedding
import Gln.Results.AllFields.TensorInduction.Reciprocity
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main
import Gln.Results.Clauses.LFunctions.Growth.ExponentsAndPoles
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Function
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open Rest.TensorInduction₂ (IsTensorInduction IsTensorInduced)

attribute [local instance 2000] Group.toDivisionMonoid

namespace Galois
variable {k K : Fld} [NumberField k] [NumberField K] {ℓ n m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {c c' : Qb ≃ₐ[k] AlgebraicClosure k} {τ : FunctorialOperations.Rep k ℓ m} {Y : Isob k}

theorem serre (a : Corresponds c σ τ Y) : HasFactors c σ τ Y := lGroups.2.2.2.2.2.2.2.2.2.2.2.1 k c ℓ m σ τ Y a

theorem move (a : Corresponds c σ τ Y) : Corresponds c' σ τ Y := (((exactLifts.2.2.1 k c' ℓ σ).2 _ _ a.geometric a.semisimple).2 _).2 a.weak

theorem exponent {w : ℤ} (a : HasWeight c σ τ Y w) {π} {x : ℝ} (u : π.f.Unitary) (mem : normTwist x π ∈ Y) : x = -(w / 2) :=
  Growth.exponent_unique u ((show AutomorphicTensorProduct.Unit (Y.map (normTwist (w / 2))) from Factor.unit a) _ (Multiset.mem_map_of_mem _ mem)) (by
    rw [LFunctionPoles.twist_twist, ofReal_neg, Factor.half, add_neg_cancel, LFunctionPoles.twist_zero])

theorem lift (B : BlockLifts.Result) {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i) {j A n} {ρ : Admissible (PadicAlgCl ℓ) k E n} {r : ComplexLGroup k E n →* GL (Fin m) ℂ}
    (att : IsAttached j σ ρ A) (alg : IsAlgebraicLGroupRep r) : (Corresponds c σ (composite c σ ρ r) Y ↔ IsLiftAlongRepresentation r A Y) ∧ (IsLiftAlongRepresentation r A Y →
    ∀ (τ : ∀ i, FunctorialOperations.Rep (E i) ℓ (n i)) (w d : Fin s → ℤ), (∀ i, HasWeight (j i) σ (τ i) (A i) (w i)) → HasDegrees r d → HasWeight c σ (composite c σ ρ r) Y (∑ i, d i * w i)) := by
  obtain ⟨-, -, -, at', -, fu⟩ := B
  replace fu (S) := fu k s E h ℓ c j σ A n S ρ att m r alg
  obtain ⟨S⟩ := ((at' k s E h ℓ c j σ A n).1 ρ att).1
  refine ⟨⟨fun y => ⟨fun i => att.elim fun _ a => (a.2 i).exact.choose_spec.rank, fun S => ((fu S).1 Y).1 y⟩, fun y => ((fu S).1 Y).2 (y.2 S)⟩,
    fun y τ w d wt deg => (fu S).2.2 _ Y (fun z => ?_) (y.2 S)⟩
  obtain ⟨e, he⟩ := S.isBlockEmbedding
  refine (congrArg (fun a => (r a).val) (show S.β (central S.x z) = ⟨(S.β (central S.x z)).left, 1⟩ from SemidirectProduct.ext rfl (he _).1)).trans
    ((deg (fun i => Units.mk0 (exp (-(z * w i / 2))) (exp_ne_zero _)) _ fun i t => ?_).trans (congrArg (· • (1 : LocalLanglandsTheory.Mat m)) ?_))
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
    refine ((he _).2 i u).trans ((congrArg (fun Z => reindex (e i) (e i) (blockDiagonal' Z)) (show _ = exp (-(z * w i / 2)) • (1 : ∀ b : {b // S.p b = i}, LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank (S.f b))) from
      funext fun b => Matrix.ext fun p q => ?_)).trans ?_)
    · obtain ⟨b, rfl⟩ := b
      obtain ⟨π, mem⟩ := Multiset.exists_mem_of_ne_zero (s := S.f b) fun o => p.pos.ne' (by rw [o]; rfl)
      rw [LGroupRepresentations.central_apply, exponent (wt _) (S.isSplitting.1 b π mem) (Multiset.mem_of_le (S.isSplitting.le b) (Multiset.mem_map_of_mem _ mem))]
      simp [one_apply, mul_div_assoc]
    · rw [blockDiagonal'_smul, blockDiagonal'_one]
      exact congrArg (fun X : LocalLanglandsTheory.Mat (n i) => exp (-(z * w i / 2)) • X) (submatrix_one_equiv (e i).symm)
  · simp only [Units.val_mk0, ← exp_int_mul, ← exp_sum, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)

theorem degrees (h : k ≤ K) {ε} {r : ComplexLGroup k (fun _ : Fin 1 => K) (fun _ => n) →* GL (Fin m) ℂ} (as : IsAsai r 0 ε) : HasDegrees r fun _ => k.relfinrank K := fun z a ha => by
  obtain ⟨e, he⟩ := as
  refine LGroupRepresentations.eq_scalar e fun p q => ?_
  simp only [he, finprod_eq_prod_of_fintype, OneMemClass.coe_one, one_mem, ite_true, one_mul, ha, inv_one, one_smul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, one_apply,
    Fintype.prod_boole, Finset.prod_const, Finset.card_univ, LGroupRepresentations.card_emb h, funext_iff]
  simp

variable {j : Qb ≃ₐ[K] AlgebraicClosure K} {ρ : FunctorialOperations.Rep K ℓ n} {B : Isob K} (co : Corresponds j σ ρ B) (h : k ≤ K) {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure k/k)} (rs : IsRestriction h res)
include co rs

theorem exists_asai {ε : ℤˣ} (hε : ε = 1 ∨ k.relfinrank K = 2) (t : IsTensorInduced res ρ τ) :
    ∃ (c' : Qb ≃ₐ[k] AlgebraicClosure k) (ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => n) (r : _ →* GL (Fin m) ℂ),
      IsAttached (fun _ => j) σ ρ' (fun _ => B) ∧ IsAsai r 0 ε ∧ ∀ g, (composite c' σ ρ' r g).val = (if g ∈ res.range then 1 else ((ε : ℤ) : PadicAlgCl ℓ)) • (τ g).val := by
  obtain ⟨c', η, ρ', att, all⟩ := Rest.TensorInduction₂.exists_cocycle h co rs
  obtain ⟨b, hb⟩ := t
  obtain ⟨r₀, b₀, as⟩ := (LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) (fun _ => n) 0).2.1 ε hε
  let b' := (η.symm.arrowCongr (.refl _)).trans b
  obtain ⟨r, hr⟩ : ∃ r : _ →* GL (Fin m) ℂ, ∀ a p q, (r a).val (b' p) (b' q) = (r₀ a).val (b₀ p) (b₀ q) :=
    ⟨(Units.map (reindexAlgEquiv ℂ ℂ (b₀.symm.trans b')).toMulEquiv.toMonoidHom).comp r₀, fun a p q => by
      show (r₀ a).val (b₀ (b'.symm (b' p))) (b₀ (b'.symm (b' q))) = _
      rw [b'.symm_apply_apply, b'.symm_apply_apply]⟩
  refine ⟨c', ρ', r, att, ⟨b', fun a p q => (hr a p q).trans (as a p q)⟩, fun g => Matrix.ext fun p q => ?_⟩
  obtain ⟨p, rfl⟩ := b'.surjective p
  obtain ⟨q, rfl⟩ := b'.surjective q
  let _ := Fintype.ofEquiv _ η.symm
  rw [Matrix.smul_apply, smul_eq_mul, show (τ g).val (b' p) (b' q) = _ from hb g _ _]
  show σ.symm ((r (toComplex σ.toRingHom (ρ'.1 (gal c' g)))).val _ _) = _
  rw [hr, as, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_mul]
  show σ.symm (if ((ρ'.1 (gal c' g)).right : GQ) ∈ Gal K then _ else _) * σ.symm (∏ t, σ (((ρ'.1 (gal c' g)).left 0 t).val (p t) (q ((ρ'.1 (gal c' g)).right⁻¹ • t)))) = _
  rw [← map_prod, σ.symm_apply_apply, ← η.prod_comp, ρ'.2, apply_ite σ.symm, map_one, map_intCast]
  refine congrArg₂ (· * ·) (if_congr (all g).1.symm rfl rfl) (Finset.prod_congr rfl fun x _ => ?_)
  obtain ⟨act, z, hz, val⟩ := (all g).2 x
  rw [val, ← hz, (System.Induce.injective rs.choose_spec.2).extend_apply, ← act]
  rfl
end Galois
open Galois

theorem directSum (R : Rest.WeilDeligneOperations₂.ResultLocal) : ForPairs DirectSum := fun F _ i ℓ n _ σ ρ A a n' ρ' B b => by
  obtain ⟨⟨-, -, -, -, -, ex, op⟩, away, above⟩ := R
  obtain ⟨⟨τ, t⟩, geo, all⟩ := (op F i ℓ n σ ρ A (((ex F i ℓ n σ ρ a.geometric).2 A).2 a.weak)).1 n' ρ' B (((ex F i ℓ n' σ ρ' b.geometric).2 B).2 b.weak)
  obtain ⟨p, wt, -⟩ := all τ (geo τ t).1 (geo τ t).2
  refine ⟨τ, t, (((exactLifts.2.2.1 F i ℓ σ).2 _ τ p.geometric (Coef.of_coefficients fun x y => ?_).2).2 _).2 p.weak, fun v V V' U hV => ?_, wt⟩
  · simp only [t _, reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm x with x | x <;> rcases finSumFinEquiv.symm y with y | y
    exacts [Coef.entry_mem a.geometric a.semisimple x y, zero_mem _, zero_mem _, Coef.entry_mem b.geometric b.semisimple x y]
  · exact ((em _).elim (above F i ℓ n σ ρ v V a.geometric · hV) fun o => (away F i ℓ n σ ρ v V a.geometric o hV).1).sum n' ρ' τ V' U b.geometric t

theorem compositeFactors : ForPairs CompositeFactors := fun F _ i ℓ n _ σ ρ A a m r τ Y alg e y => by
  obtain ⟨τ', e', co, -⟩ := exactLifts.2.2.2.2.2.2.2.2 F i ℓ n σ ρ A a m r alg
  obtain rfl : τ' = τ := MonoidHom.ext fun g => Units.ext (Matrix.ext fun p q => σ.injective (congrArg (fun z : GL (Fin m) ℂ => z.val p q) ((e' g).trans (e g).symm)))
  refine ⟨Galois.serre ((co Y).2 y), fun v V T hV t => ?_⟩
  rw [show localLFactorInv Y v = ParameterLFactorInv (finiteParameter (ptV F v) Y) from rfl, show localEpsilonFactor Y v = epsPsi _ _ (finiteParameter (ptV F v) Y) from rfl, ← (y.fin v V T ((a.weilDeligne v).2 V hV) t).2]
  exact ⟨funext fun s => WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (ptV F v) m _ s, funext fun s =>
    (WeilDeligneTheory.localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (ptV F v) m _ _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2⟩

theorem factors (B : BlockLifts.Result) : Factors := fun _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ att alg =>
  have ⟨key, wt⟩ := Galois.lift B h att alg
  ⟨key, fun y => ⟨Galois.serre (key.2 y), fun τ w d _ => wt y τ w d⟩⟩

theorem tensorInduction (B : BlockLifts.Result) (T : Rest.TensorInduction₂.Result) (L : TensorLifts) : ForPairs TensorInduction := fun K _ j ℓ n _ σ ρ A co k _ c h res ε rs hε => by
  obtain ⟨-, -, -, li, -, ga⟩ := T
  obtain ⟨⟨τ, t⟩, ga⟩ := (ga K j ℓ n σ ρ A co k c h).2 res rs
  refine ⟨let ⟨_, _, _, _, _, e⟩ := exists_asai co h rs hε t; ⟨_, _, τ, t, e⟩, fun m T ⟨τ, t, hT⟩ => ?_⟩
  obtain ⟨c', ρ', r, att, as, e⟩ := exists_asai co h rs hε t
  obtain rfl : composite c' σ ρ' r = T := MonoidHom.ext fun g => Units.ext ((e g).trans (hT g).symm)
  obtain ⟨rk, alg, -⟩ := ((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) _ 0).2.2 m r).2 ε as
  have l (Y) := L.1 k 1 (fun _ => K) (fun _ => h) (fun _ => A) _ m r 0 ε Y (fun _ => co.exact.choose_spec.rank) as
  have key (Y) : Corresponds c σ (composite c' σ ρ' r) Y ↔ IsTensorInduction k ε A Y := .trans ⟨move, move⟩ ((Galois.lift B (fun _ => h) att alg).1.trans (l Y))
  refine ⟨rk, fun Y => ⟨key Y, fun y => ⟨Galois.serre ((key Y).2 y), fun w wt => ?_⟩⟩, fun ι a ha => ?_⟩
  · obtain ⟨u, ex⟩ := ((key Y).2 y).exact
    exact ex.congr_weight fun π mem => (System.weight_eq ((Galois.lift (c := c') B (fun _ => h) att alg).2 ((l Y).2 y) (fun _ => ρ) (fun _ => w) _ (fun _ => wt) (degrees h as)) ex mem).trans
      (Fin.sum_univ_one _)
  obtain ⟨Y, y, -⟩ := (li k K h ε A).1 hε
  obtain ⟨Y₀, y₀, -⟩ := (li k K h 1 A).1 (.inl rfl)
  obtain ⟨u, own, -⟩ := (((key Y).2 y).exact.choose_spec.weights ι).1
  have down {τ : FunctorialOperations.Rep k ℓ m} {Y} (y : Corresponds c σ τ Y) := ((exactOperations.2.2.2.2.2.2.2.2.2.2.1 k c ℓ m σ τ Y y K j h).2 res rs).2.2 ι
  have one := down ((key Y).2 y) u own
  rw [show (composite c' σ ρ' r).comp res = τ.comp res from MonoidHom.ext fun g => Units.ext ((e _).trans (by rw [ite_eq_left ⟨g, rfl⟩, one_smul]; rfl))] at one
  exact one.hasWeightsAt.unique (down (((ga m τ t).1 Y₀).2 y₀) _ (((ga m τ t).2 ι).2 a ha)).hasWeightsAt ▸ own

end SectionsAndComplements.Close.LawsOfLifts
