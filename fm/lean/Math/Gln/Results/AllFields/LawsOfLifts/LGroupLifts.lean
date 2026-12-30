import Gln.Results.AllFields.LawsOfLifts.SumsAndTwists

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
namespace Law

variable {F : Type} [Field F] [NumberField F] {x ε rec} {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n) {r : LGroup ℂ F E n →* GL (Fin m) ℂ}
  (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (Ch : A_charts) (M : A_models)
include L

theorem alg : IsHolomorphic r ↔ LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom) :=
  (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).1.algebraic m r).1.symm.trans (C.algebraic_iff r)

include C in
theorem degrees (hol : IsHolomorphic r) : ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ), LawsOfLifts.IsSumOf r (p := p) a ∧ ∀ j, IsHolomorphic (a j) ∧ HasDegrees (a j) (d j) := by
  obtain ⟨c, p, t, d, e, u⟩ := ((LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.1 C.k s C.K C.le).2.2 n m _ ((alg C L).1 hol)).1
  obtain ⟨t, rfl⟩ : ∃ t' : ∀ j, LGroup ℂ F E n →* _, (fun j => (t' j).comp C.Φ.toMonoidHom) = t :=
    ⟨fun j => (t j).comp C.Φ.symm.toMonoidHom, funext fun j => MonoidHom.ext fun g => congrArg (t j) (C.Φ.symm_apply_apply g)⟩
  exact ⟨c, p, t, d, C.Φ.surjective.forall.2 e, fun j => ⟨(alg C L).2 (u j).1, (degrees_iff C _ _).2 (u j).2⟩⟩

variable {C} {ψ : ∀ i, Fam (E i) (n i)} {A : ∀ i, Isob (C.K i)} (a : ∀ i, Has (C.τ i) (ψ i) (A i)) (hol : IsHolomorphic r) {χ : Fam F m} {Y : Isob C.k}
include Ch a hol

theorem down : IsFunctorialLift r ψ χ ↔ ∃ Y, Has C.σ χ Y ∧ LawsOfLifts.IsLiftAlongRepresentation (r.comp C.Φ.toMonoidHom) A Y :=
  ((((Ch x ε rec L F s E n C.k C.σ).2 C.J).2 C.K C.τ C.Φ ψ A (isChart C) a).1 m r).2.2 χ hol

variable (z : LawsOfLifts.IsLiftAlongRepresentation (r.comp C.Φ.toMonoidHom) A Y)
include z

theorem has : IsFunctorialLift r ψ χ ↔ Has C.σ χ Y :=
  (down L Ch a hol).trans ⟨fun ⟨_, p, q⟩ => (((LawsOfLifts.result.1.1.1 C.k s C.K C.le).2 A n z.1).2 m _ ((alg C L).1 hol)).1.unique q z ▸ p, fun p => ⟨Y, p, z⟩⟩

variable (b : Has C.σ χ Y)
include b

theorem contragredient : IsHolomorphic (dual r) ∧ ∀ χ', IsFunctorialLift (dual r) ψ χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ' := by
  obtain ⟨p, q, -⟩ := (LawsOfLifts.result.1.1.2.2.1 C.k s C.K C.le A n).1 m _ Y ((alg C L).1 hol) z
  replace p := (alg C (r := dual r) L).2 p
  exact ⟨p, fun χ' => (has L Ch a p q).trans (dual_iff L b χ').symm⟩

theorem pair {m'} {r' : _ →* GL (Fin m') ℂ} {χ'} (hol' : IsHolomorphic r') (y' : IsFunctorialLift r' ψ χ') : (∀ t, IsTensor r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ χ.IsTensorFamily χ' Z) ∧
    (∃ t, Rest.WeilDeligneOperations₂.IsSum r r' t) ∧ ∀ t, Rest.WeilDeligneOperations₂.IsSum r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ IsSum₂ χ χ' Z := by
  obtain ⟨Y', b', z'⟩ := (down L Ch a hol').1 y'
  obtain ⟨-, -, ten, sum⟩ := ((LawsOfLifts.result.1.1.2.2.1 C.k s C.K C.le A n).1 m _ Y ((alg C L).1 hol) z).2.2.2 m' _ Y' ((alg C L).1 hol') z'
  refine ⟨fun t e => ?_, Rest.WeilDeligneOperations₂.exists_isSum r r', fun t e => ?_⟩
  · obtain ⟨p, q⟩ := ten (t.comp C.Φ.toMonoidHom) fun g => e (C.Φ g)
    exact ⟨(alg C L).2 p, fun Z => (down L Ch a ((alg C L).2 p)).trans ((exists_congr fun W => and_congr_right' (q W)).trans (tensor_iff_exists_isProduct L b b' Z).symm)⟩
  · have p := sum_algebraic ((alg C L).1 hol) ((alg C L).1 hol') (t := t.comp C.Φ.toMonoidHom) fun g => e (C.Φ g)
    exact ⟨(alg C L).2 p, fun Z => (has L Ch a ((alg C L).2 p) (sum _ _ p fun g => e.charpoly (C.Φ g))).trans (sum₂_iff b b').symm⟩

include M in
theorem twist (d) (ξ : Fin s → Fam F 1) (η : ∀ i, Fam (E i) 1) (ψ' χ') (dg : HasDegrees r d) (u : ∀ i, Isobaric rec (ξ i) .univ ∧ (ξ i).Res (η i) ∧ IsTwisted ![η i] 1 (ψ i) (ψ' i)) :
    IsFunctorialLift r ψ' χ' ↔ IsTwisted ξ d χ χ' := by
  obtain ⟨-, prod, tw⟩ := LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.1 C.k s C.K C.le
  have al := (alg C L).1 hol
  choose ξ' p using fun i => hecke L C.σ (u i).1
  choose Z q bc using fun i => (res_iff L (C.comm i) (p i) _).1 (u i).2.1
  choose η' e using fun i => FunctorialOperations.exists_hecke (has_rank L (q i))
  obtain rfl := funext e
  obtain ⟨ζ, e⟩ := prod ξ' d
  have w := ((tw n m _ al).2 1 (fun _ => m) (fun _ => r.comp C.Φ.toMonoidHom) (fun _ => d) (fun _ => by rw [Fin.prod_univ_one]) (fun _ => ⟨al, (degrees_iff C r d).1 dg⟩) A (fun _ => Y) z.1 fun _ => z).1
    ξ' η' (fun _ => ζ) bc fun _ => e
  rw [Fin.sum_univ_one] at w
  exact (has L Ch (fun i => (twisted_iff (M x ε rec L _) (a i) (q i) _).1 (u i).2.2) hol w).trans ((M x ε rec L F _ _ _ _ _ b).1 _ ξ d ξ' ζ χ' p e).symm

end Law
open Law

theorem a_lawsA (Ch : A_charts) (M : A_models) : A_lawsA := fun x ε rec L F _ _ s E _ _ _ n ψ I m r χ hol y => by
  obtain ⟨C⟩ := (st_chart x ε rec L F s E n).1
  choose A a _ using fun i => has_of L (C.τ i) (I i)
  obtain ⟨Y, b, z⟩ := (down L Ch a hol).1 y
  refine ⟨Law.contragredient L Ch a hol z b, fun m' r' χ' hol' y' => ⟨System.exists_isTensor r r', pair L Ch a hol z b hol' y'⟩, fun c p t X e u => ?_, fun i l r' X Z st i' al => ?_,
    fun i e c as => ?_, degrees C L hol, twist L Ch M a hol z b⟩
  · choose B p q using fun j => (down L Ch a (u j).1).1 (u j).2
    exact (sum_iff p χ).2 ((has L Ch a hol (lift_sum C.le z.1 ((alg C L).1 hol) (a := fun j => (t j).comp C.Φ.toMonoidHom) (fun g => e (C.Φ g)) fun j => ⟨(alg C L).1 (u j).1, q j⟩)).1 y)
  · obtain ⟨-, p, q⟩ := ((((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.1 ψ I).2 m r hol).2 X
    exact ((q ((p i st).2 i')).2 l r' Z al).2.symm
  · exact ((M x ε rec L (E i) _ _ _ _ _ (a i)).2.2 F C.k (C.le i) C.σ e m χ (C.comm i) c).2
      ⟨Y, b, (LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.2.1.1 C.k s C.K C.le A n m _ i e Y z.1 ((C.asai_iff r i e c).1 as)).1 z⟩

end SectionsAndComplements.Close.Gq
