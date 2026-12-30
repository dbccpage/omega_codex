import Gln.Results.AllFields.LawsOfLifts.CharpolyContinuity
import Gln.Results.AllFields.LawsOfLifts.TransferProperties
import Gln.Results.AllFields.LawsOfLifts.SatakeElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI satI)
open BlockLifts (Splitting IsBlockEmbedding)


namespace Tr
variable {k : Fld} {s s' : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ}

theorem continuous_pow {X : Type} [TopologicalSpace X] {F : X → ComplexLGroup k E n} {γ} (e : ∀ x, (F x).right = γ) (c : Continuous fun x => (F x).left) (f : ℕ) (i y z) :
    Continuous fun x => ((F x ^ f).left i y).val.charpoly.eval z := by
  refine continuous_charpoly ?_ z
  induction f generalizing y with
  | zero => simpa only [pow_zero] using continuous_const
  | succ f ih =>
    refine (continuous_product (Units.continuous_val.comp (continuous_pi_iff.1 (continuous_pi_iff.1 c i) y)) (ih (γ⁻¹ • y))).congr fun x => ?_
    rw [pow_succ', ← e x]
    rfl

theorem charpoly_conj {a c : ComplexLGroup k E n} {i y} (p : a.right • y = y) (q : c.right • y = y) : ((c * a * c⁻¹).left i y).val.charpoly = (a.left i y).val.charpoly := by
  let R := SatakeAux.entry (.id (ComplexLGroup k E n)) SemidirectProduct.rightHom (fun _ => rfl) i y
  show (R (⟨c, q⟩ * ⟨a, p⟩ * ⟨c, q⟩⁻¹)).val.charpoly = (R ⟨a, p⟩).val.charpoly
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]

variable [NumberField k] [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)] (h : ∀ i, k ≤ E i)

theorem eq_of_satake {A B : ∀ i, Isob (E i)} (p : ∀ᶠ v in cofinite, ∃ a : ComplexLGroup k E n, IsSatake h A v a ∧ IsSatake h B v a) : A = B :=
  funext fun i => AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn _ _ _ ((BaseChangeAndInduction.eventually_placeUnder (h := h i) p).mono fun w ⟨_, a, b⟩ =>
    have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h i) (w := w) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
    have e := O.eq.trans (congrArg (· • _) (inv_inv _).symm)
    (a.2.2 i ⟨_, inv_mem O.mem⟩ w e).symm.trans (b.2.2 i ⟨_, inv_mem O.mem⟩ w e))

theorem satake (C : St_class) (h' : ∀ i, k ≤ E' i) {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} (hu : IsLHomomorphism u) {A B} (b : IsTransferAlongLHomomorphism A u B) :
    ∀ᶠ v in cofinite, ∀ a, IsSatake h A v a → IsSatake h' B v (u a) := by
  obtain ⟨S⟩ := split h b.1
  obtain ⟨l⟩ := (exactLifts.2.2.2.2.2.2.1 k _ _ S.f fun j => ⟨h _, S.isSplitting.1 j⟩).2.2.1
  have c := ((Rest.Hom.criterion k s E h s' E' h' n n' u).2.1.1 hu).2.1
  filter_upwards [satake_of_character h A, satake_of_character h' B, satake_traces h A, eventually_all.2 fun j => frobenius_pow (h' j)] with v p p' tr fr a sa
  let T := S.β.comp (BlockLifts.twisted S l v)
  have ri (g) : ((T g).right : GQ) = g.1 := (congrArg Subtype.val ((S.isBlockEmbedding.right _).trans (mul_one _))).trans (l.isFin v g).1
  have e : (T (⟨_, sa.1⟩, 1)).right = a.right := Subtype.ext (ri _)
  replace p := p T ri (fun g i t => (transfer h S l i t).1 v g) (⟨_, sa.1⟩, 1) sa.2.1
  replace p' := p' (u.comp T) (fun g => (congrArg Subtype.val (hu.1 _)).trans (ri g)) (fun g i t => (b.2 S l i t).1 v g) (⟨_, sa.1⟩, 1) sa.2.1
  refine ⟨hu.1 a ▸ sa.1, hu.1 a ▸ sa.2.1, fun j t w o => .trans (congrArg _ (Polynomial.funext fun z => ?_)) (p'.2.2 j t w o)⟩
  refine C k s E h n a.right (fun a => ((u a ^ AutomorphicTensorProduct.fd (h' j) w).left j t).val.charpoly.eval z) ?_ (fun a' d q q' => ?_) _ _ rfl e (tr _ _ sa p e)
  · have c := c.comp (Continuous.prodMk_left a.right)
    exact continuous_pow (F := fun b => u ⟨b, a.right⟩) (γ := a.right) (fun _ => hu.1 _) c ..
  · beta_reduce
    rw [map_mul, map_mul, map_inv, conj_pow, charpoly_conj]
    · rw [right_pow, hu.1, q]
      exact (smul_eq_iff _ t).2 ((weil.le (ptV (E' j) w)).2 (fr j _ sa.1 sa.2.1 t w o).1).2
    · rw [hu.1, q', one_smul]
end Tr
open Tr

theorem transfers (C : St_class) (H : Rest.Hom.Result) : Transfers := fun k _ s E _ h s' E' _ h' A n n' u rk hu => by
  obtain ⟨S⟩ := split h rk
  have hv := comp hu (lHom S)
  have one : ∃! B, IsTransferAlongLHomomorphism A u B := (existsUnique_congr (transfer_split H h h' hu S)).2 ((H.2.1.2.1 k _ _ (fun _ => h _) S.f S.x S.isSplitting.1).2 s' E' n' _ h' hv).1
  refine ⟨one, fun B => ⟨fun p => ?_, fun b => ⟨ranks H h' (fun _ => h _) S.isSplitting.1 hv (b.2 S), satake h C h' hu b, fun m r Y alg => lift_transfer H h h' hu b alg Y,
    fun _ _ _ h'' _ w D hw => (transfer_split H h h'' (comp hw hu) S D).trans (transfer_iff H h' (fun _ => h _) S.isSplitting.1 hv (b.2 S) h'' hw D).symm⟩⟩⟩
  obtain ⟨B', b, -⟩ := one
  rwa [eq_of_satake h' ((p.and (satake h C h' hu b)).mono fun v ⟨⟨a, x, y⟩, z⟩ => ⟨_, y, z a x⟩)]

end SectionsAndComplements.Close.LawsOfLifts
