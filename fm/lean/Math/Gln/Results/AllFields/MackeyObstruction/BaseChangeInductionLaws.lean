import Gln.Results.AllFields.MackeyObstruction.FunctorialProductLaws
import Gln.Results.AllFields.Descent.BaseChangeInduction
import Gln.Results.AllFields.Descent.GaloisTheory
import Gln.Results.AllFields.Descent.Descent

set_option autoImplicit false

open NumberField Matrix

namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry DescentOverNumberFields Desc LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace OnModel
variable {x : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

omit [NumberField k] [NumberField K] in
theorem exists_submodel (σ : k ≃+* K) (φ : F →+* K) : ∃ (f : Fld) (_ : NumberField f) (h : f ≤ k) (s : f ≃+* F), ∀ a, σ (AutomorphicRepresentationsGL.incl h a) = φ (s a) :=
  let e := (k.val.comp (σ.symm.toRingHom.comp φ).toRatAlgHom).equivFieldRange.toRingEquiv
  ⟨_, .of_ringEquiv _ _ e, fun _ ⟨a, o⟩ => o ▸ (σ.symm (φ a)).2, e.symm, e.surjective.forall.2 fun a => (σ.apply_symm_apply (φ a)).trans (congrArg φ (e.symm_apply_apply a).symm)⟩

theorem down {h : f ≤ k} {A B n} {r : Formal.Rep k n} (b : Transfer.IsBaseChange h A B) (c : Formal.Corresponds r B) : ∃ ρ : Formal.Rep f n, Formal.Corresponds ρ A := by
  rw [← c.type.2.2, (((CliffordTheory.bc transfers_holds f k h A).2 B).2 b).1]
  refine Formal.exists_rep (((descents.2.2.2.1 f k h B).1 A b).1 c.type.1) (Formal.artinType_of fun π m τ z hz => ?_)
  obtain ⟨τ', rfl⟩ : ∃ τ' : k →+* ℂ, τ'.comp (AutomorphicRepresentationsGL.incl h) = τ :=
    letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
    ⟨ComplexEmbedding.lift k τ, ComplexEmbedding.lift_comp_algebraMap k τ⟩
  have : z ∈ BaseChangeAndInduction.pE A (τ'.comp (AutomorphicRepresentationsGL.incl h)) := Multiset.mem_bind.2 ⟨π, m, hz⟩
  rw [← b.complex, c.pE] at this
  exact Multiset.eq_of_mem_replicate this

variable [Algebra F K]

section
variable {h : f ≤ k} {d : CF f ≃ CuspidalRepresentation F} {e : CF k ≃ CuspidalRepresentation K} (m : Moves rec h d e) {A : Isob f} {B : Isob k}
include m
theorem baseChange_map_eq (b : Transfer.IsBaseChange h A B) : bc rec K (A.map d) = B.map e :=
  ((iff_epsilon ((bij e).existsUnique_iff.2 ((existsUnique_congr (m.baseChange A)).2 (CliffordTheory.bc transfers_holds f k h A).1)) _).1 ((m.baseChange A B).2 b)).symm

theorem automorphicInduction_map (b : Transfer.IsInduction h B A) : ai rec F (B.map e) = A.map d :=
  ((iff_epsilon ((bij d).existsUnique_iff.2 ((existsUnique_congr (m.induction B)).2 (CliffordTheory.ai transfers_holds f k h B).1)) _).1 ((m.induction B A).2 b)).symm
end

variable (rec F K) in
def Action : Prop := ∃ c : Gal(K/F) →* Equiv.Perm (CuspidalRepresentation K), ∀ g, (∀ B B', IsConjugate rec g B B' ↔ B' = B.map (c g)) ∧
  (∀ B B', mul rec (B.map (c g)) (B'.map (c g)) = (mul rec B B').map (c g)) ∧ ∀ π, (c g π).1.1 = π.1.1 ∧ (IsFinite rec π → IsFinite rec (c g π))

variable (L : LocalCorrespondence.IsLocalLanglandsData x ε rec)
include L

theorem tower (M : Type) [Field M] [NumberField M] [Algebra F M] [Algebra M K] (o : ∀ y, algebraMap F K y = algebraMap M K (algebraMap F M y)) :
    (∀ A : Sum F, bc rec K (bc rec M A) = bc rec K A) ∧ ∀ B : Sum K, ai rec F (ai rec M B) = ai rec F B := by
  obtain ⟨k, _, ⟨σ⟩⟩ := models.2.2.2.1.1.1 K
  obtain ⟨l, _, i, t, c⟩ := exists_submodel σ (algebraMap M K)
  obtain ⟨f, _, h, s, c'⟩ := exists_submodel t (algebraMap F M)
  obtain ⟨d, a⟩ := st_along x ε rec L f F s
  obtain ⟨u, a'⟩ := st_along x ε rec L l M t
  obtain ⟨e, a''⟩ := st_along x ε rec L k K σ
  have m := st_moves x ε rec L f l F M h s t c' d u a a'
  have m' := st_moves x ε rec L l k M K i t σ c u e a' a''
  have m'' := st_moves x ε rec L f k F K (h.trans i) s σ (fun y => (c (AutomorphicRepresentationsGL.incl h y)).trans (by rw [c', o])) d e a a''
  refine ⟨(bij d).2.forall.2 fun A => ?_, (bij e).2.forall.2 fun B => ?_⟩
  · obtain ⟨B, y, -⟩ := (CliffordTheory.bc transfers_holds f l h A).1
    obtain ⟨Z, z, -⟩ := (CliffordTheory.bc transfers_holds l k i B).1
    rw [baseChange_map_eq m y, baseChange_map_eq m' z, baseChange_map_eq m'' ((((transfers_formal f l h A A B B).1 y).2.2 k i Z).1 z)]
  · obtain ⟨A, y, -⟩ := (CliffordTheory.ai transfers_holds l k i B).1
    obtain ⟨Z, z, -⟩ := (CliffordTheory.ai transfers_holds f l h A).1
    rw [automorphicInduction_map m' y, automorphicInduction_map m z, automorphicInduction_map m'' ((((transfers_formal l k i A A B B).2.1 y).2.2.1 f h Z).1 z)]

theorem descent : DescentOverNumberFields.Descent rec F K := st_descent st_along st_moves st_fields st_gal st_trivial x ε rec L F K

theorem laws_of (act : Action rec F K) : ExtensionLaws rec F K := by
  obtain ⟨f, k, _, _, h, s, σ, c⟩ := models.2.2.2.1.1.2 F K
  obtain ⟨d, a⟩ := st_along x ε rec L f F s
  obtain ⟨e, b⟩ := st_along x ε rec L k K σ
  have m := st_moves x ε rec L f k F K h s σ c d e a b
  obtain ⟨θ, t⟩ := Model.exists_transport s
  obtain ⟨θ', t'⟩ := Model.exists_transport σ
  have T := transfers_holds
  have P := exactOperations.2.2.2.1
  have D := (bij d).2
  have E := (bij e).2
  choose β p using fun A => (CliffordTheory.bc T f k h A).1.exists
  choose α q using fun B => (CliffordTheory.ai T f k h B).1.exists
  refine ⟨fun A => iff_epsilon ((descent L).exist.1 A), fun B => iff_epsilon ((descent L).exist.2.1 B), D.forall₂.2 fun A A' => ?_, E.forall₂.2 fun B B' => ?_,
    D.forall.2 fun A => ?_, E.forall.2 fun B => ?_, D.forall₂.2 fun A A' => ?_, D.forall.2 fun A => E.forall.2 fun B => ?_,
    d.surjective.forall.2 fun τ => e.surjective.forall.2 fun π => ?_, fun n r => D.forall.2 fun A res i y => ?_, fun n r => D.forall.2 fun A y => ?_, tower L, act⟩
  · rw [← Multiset.map_add, baseChange_map_eq m (p A), baseChange_map_eq m (p A'), baseChange_map_eq m ((p A).add (p A')), Multiset.map_add]
  · rw [← Multiset.map_add, automorphicInduction_map m (q B), automorphicInduction_map m (q B'), automorphicInduction_map m ((q B).add (q B')), Multiset.map_add]
  · rw [baseChange_map_eq m (p A), rank_map a, rank_map b, (((CliffordTheory.bc T f k h A).2 _).2 (p A)).1]
  · rw [automorphicInduction_map m (q B), rank_map a, rank_map b, (((CliffordTheory.ai T f k h B).2 _).2 (q B)).1, Model.degree h s σ]
  · obtain ⟨Y, y, -⟩ := ((P f A).1 A').1
    obtain ⟨Z, z, -⟩ := ((P k (β A)).1 (β A')).1
    rw [mul_map a y, baseChange_map_eq m (p A), baseChange_map_eq m (p A'), mul_map b z, baseChange_map_eq m (((((transfers_formal f k h A A' _ _).1 (p A)).2.1 (p A')).2 Y Z y.weak).2 z.weak)]
  · obtain ⟨Y, y, -⟩ := ((P k (β A)).1 B).1
    obtain ⟨Z, z, -⟩ := ((P f A).1 (α B)).1
    rw [baseChange_map_eq m (p A), automorphicInduction_map m (q B), mul_map b y, mul_map a z, automorphicInduction_map m (CliffordTheory.proj T (p A) (q B) y z)]
  · classical
    rw [← Multiset.map_singleton, ← Multiset.map_singleton, baseChange_map_eq m (p _), automorphicInduction_map m (q _), Multiset.count_map_eq_count' _ _ e.injective, Multiset.count_map_eq_count' _ _ d.injective,
      CliffordTheory.frobenius T (p _) (q _)]
  · rw [baseChange_map_eq m (p A), artin b t' st_gal, ← (comp_iff θ θ' r res _).1 rfl]
    exact (((Formal.result.2.2.2.2.2.2.2.2.1 f n _ A ((artin a t st_gal r A).1 y) k h).2 _ (((st_fields f k F K h s σ c).2 θ θ' t t' res).1 i)).2 _).2 (p A)
  · rw [baseChange_map_eq m (p A), artin b t' st_gal] at y
    exact ((pull θ).exists.1 (down (p A) y)).imp fun ρ => (artin a t st_gal ρ A).2

omit [NumberField F] in
theorem conjugate_one (B B' : Sum K) : IsConjugate rec (1 : Gal(K/F)) B B' ↔ B' = B := by
  obtain ⟨k, _, ⟨σ⟩⟩ := models.2.2.2.1.1.1 K
  obtain ⟨e, b⟩ := st_along x ε rec L k K σ
  obtain ⟨B, rfl⟩ := (bij e).2 B
  let _ := (1 : Gal(K/F)).toRingEquiv.toRingHom.toAlgebra
  exact (iff_epsilon ((descent L).exist.1 _) B').trans (Eq.congr_right
    (baseChange_map_eq (st_moves x ε rec L k k K K le_rfl σ σ (fun _ => rfl) e e b b) (((CliffordTheory.bc transfers_holds k k le_rfl B).2 B).1.2 (AutomorphicTensorProduct.isWeakBaseChange_refl B))))

theorem laws_of_surjective (o : Function.Surjective (algebraMap F K)) : ExtensionLaws rec F K := laws_of L ⟨1, fun g => by
  obtain rfl : g = 1 := AlgEquiv.ext (o.forall.2 g.commutes)
  simp [conjugate_one L]⟩
end OnModel
open OnModel

theorem st_extension : St_extension := fun x ε rec L F K _ _ _ _ _ => laws_of L <| by
  let i (g : Gal(K/F)) : Algebra K K := g.toRingEquiv.toRingHom.toAlgebra
  let b (g) := @bc rec K _ _ K _ _ (i g)
  have E (g) := @laws_of_surjective x ε rec K K _ _ _ _ (i g) L g.surjective
  have iff (g B B') : IsConjugate rec g B B' ↔ B' = b g B := letI := i g; (E g).bc_iff B B'
  have card (g B) : (b g B).card = B.card := let ⟨_, y, z⟩ := (descent L).exist.2.2.1 g B; (z _).1 ((iff ..).2 rfl) ▸ y
  choose c p using fun g π => Multiset.card_eq_one.1 (card g {π})
  have map (g B) : b g B = B.map (c g) := letI := i g; B.induction_on (Multiset.card_eq_zero.1 (card g 0)) fun π B y =>
    ((E g).baseChange_map_add {π} B).trans ((congrArg₂ (· + ·) (p g π) y).trans (Multiset.map_cons ..).symm)
  refine ⟨MonoidHom.toHomPerm ⟨⟨c, funext fun π => Multiset.singleton_inj.1 ((p 1 π).symm.trans ((conjugate_one L ..).1 ((iff ..).2 rfl)))⟩, fun g h => funext fun π => ?_⟩,
    fun g => ⟨fun B B' => (iff g B B').trans (Eq.congr_right (map g B)), fun B B' => ?_, fun π => ?_⟩⟩
  · exact Multiset.singleton_inj.1 ((p _ π).symm.trans (((@tower x ε rec K K _ _ _ _ (i (g * h)) L K _ _ (i h) (i g) fun _ => rfl).1 {π}).symm.trans ((congrArg (b g) (p h π)).trans (p g _))))
  all_goals let _ := i g
  · exact (congrArg₂ _ (map g B) (map g B')).symm.trans (((E g).mul_compatibility B B').symm.trans (map g _))
  · obtain ⟨res, y⟩ := (descent (F := K) (K := K) L).exist.2.2.2
    exact ⟨show (c g π).1.1 = _ by simpa [rank] using (congrArg rank (p g π)).symm.trans ((E g).rank_base_change {π}), fun ⟨r, z⟩ => ⟨_, (congrArg (IsArtin rec · _) (p g π)).mp ((E g).restriction 1 r _ res y z)⟩⟩

end SectionsAndComplements.Close.Gu
