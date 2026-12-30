import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields.Desc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf twI)
open Model (IsTransport)

section
variable {α β : Type} (e : α ≃ β)
theorem bij : Function.Bijective (Multiset.map e) := ⟨Multiset.map_injective e.injective, Multiset.map_surjective_of_surjective e.surjective⟩

theorem single [DecidableEq α] [DecidableEq β] (A X : Multiset α) : (∃ π, A.map e = {π} ∧ (X.map e).count π = 1) ↔ ∃ π, A = {π} ∧ X.count π = 1 :=
  e.surjective.exists.trans (exists_congr fun π => and_congr ((bij e).1.eq_iff (b := {π})) (by rw [Multiset.count_map_eq_count' _ _ e.injective]))

variable {G G' L L' H : Type} [Group G] [Group G'] [Group L] [Group L'] [Group H] (θ : G ≃* G') (θ' : L ≃* L')
theorem pull : Function.Surjective fun ρ : G' →* H => ρ.comp θ.toMonoidHom := fun ρ =>
  ⟨ρ.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (θ.symm_apply_apply g)⟩

theorem pull₂ : Function.Surjective fun r : L' →* G' => θ.symm.toMonoidHom.comp (r.comp θ'.toMonoidHom) := fun r =>
  ⟨θ.toMonoidHom.comp (r.comp θ'.symm.toMonoidHom), MonoidHom.ext fun g => (θ.symm_apply_apply (r (θ'.symm (θ' g)))).trans (congrArg r (θ'.symm_apply_apply g))⟩

theorem comp_iff (ρ : G' →* H) (r : L' →* G') (τ : L' →* H) :
    ρ.comp r = τ ↔ (ρ.comp θ.toMonoidHom).comp (θ.symm.toMonoidHom.comp (r.comp θ'.toMonoidHom)) = τ.comp θ'.toMonoidHom :=
  (MonoidHom.cancel_right (f := θ'.toMonoidHom) θ'.surjective).symm.trans (Eq.congr_left (MonoidHom.ext fun g => congrArg ρ (θ.apply_symm_apply (r (θ' g))).symm))
end

variable {rec : LocalCorrespondence.Rec} {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {s : f ≃+* F} {d : CF f ≃ CuspidalRepresentation F} {e : CF k ≃ CuspidalRepresentation K} {θ : Gal(AlgebraicClosure f/f) ≃* Gal(AlgebraicClosure F/F)} {θ' : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure K/K)}

theorem singleton_cuspidal_eq_iff {π : CF k} {ρ : AutomorphicRepresentationsGL.Cusp k (Fin π.rk)} : ({cf ρ π.2} : Isob k) = {π} ↔ ρ = π.f :=
  ⟨fun i => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 i))).2, by rintro rfl; rfl⟩

theorem invariant [Algebra F K] {h : f ≤ k} (m : Moves rec h d e) (B : Isob k) : IsInvariant rec F (B.map e) ↔ ∀ t ∈ Transfer.aut h, BaseChangeAndInduction.cjI t.toRingEquiv B = B := by
  obtain ⟨t, r, j⟩ := m.conjugate
  refine (forall_congr' fun g => (j g B B).trans eq_comm).trans ⟨fun x u y => ?_, fun x g => x _ (r.le ⟨g, rfl⟩)⟩
  obtain ⟨g, rfl⟩ := r.ge y
  exact x g

theorem up [Algebra F K] {h : f ≤ k} (m : Moves rec h d e) (B : Isob k) : (∃ A : Sum F, IsBaseChange rec A (B.map e)) ↔ ∃ A, Transfer.IsBaseChange h A B :=
  (bij d).2.exists.trans (exists_congr fun A => m.baseChange A B)

variable (a : Along rec s d)
include a
theorem unitary (A : Isob f) : IsUnitary (A.map d) ↔ AutomorphicTensorProduct.Unit A := Multiset.forall_mem_map_iff.trans (forall₂_congr fun π _ => a.unitary π)

theorem twist (η : AutomorphicRepresentationsGL.Hecke f) (A Y : Isob f) : IsProduct rec (A.map d) {d (cf η.cusp one_pos)} (Y.map d) ↔ Y = twI η A :=
  have p := exactOperations.2.2.2.1 f A
  (a.product A (LocalLanglandsTheory.isobaricOfHecke η) Y).trans ⟨fun y => (p.1 _).1.unique y (p.2.1 η), fun y => y ▸ p.2.1 η⟩

variable (t : IsTransport s θ)
include t
theorem corresponds {ℓ n : ℕ} [Fact ℓ.Prime] {ι} {ρ : Galois F (PadicAlgCl ℓ) n} {A ψ} (i) (x : IsFamily rec (A.map d) ψ) (g : Model.Geometric ρ) (y : IsSemisimple ρ)
    (z : Model.Matching ι ρ ψ) : FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A :=
  have g := g.move t
  (((exactOperations.2.2.1 f i ℓ ι).2 n _ ⟨g.1, g.2, g.3⟩ ((Model.semisimple_iff θ ρ).1.2 y)).2 A).2 ((Model.matching_iff t ((a.family n ψ A).1 x)).1 z)

variable (G : St_gal)
include G
theorem artin {n : ℕ} (r : Galois F ℂ n) (A : Isob f) : IsArtin rec (A.map d) r ↔ Formal.Corresponds (r.comp θ.toMonoidHom) A := by
  refine ⟨fun ⟨c, φ, x, y⟩ => (G f F s θ n r φ A t ((a.family n φ A).1 x)).1 ⟨c, y⟩, fun c => ?_⟩
  obtain rfl := (Formal.result.2.2.2.2.2.2.1 f n _ A c).type.2.2
  obtain ⟨φ, x⟩ := a.forms.exist A
  have y := (G f F s θ _ r φ A t x).2 c
  exact ⟨y.1, φ, (a.family _ φ A).2 x, y.2⟩

variable [Algebra F K] {h : f ≤ k} (T : St_trivial)
  (R : ∀ res, IsRestriction res ↔ MainClauses.ArithmeticGeometry.IsRestriction h (θ.symm.toMonoidHom.comp (res.comp θ'.toMonoidHom)))
include T R
omit [NumberField K]
theorem belongs (ξ : CF f) : Belongs rec K (d ξ) ↔ Transfer.IsBaseChange h {ξ} (ξ.rk • {normPower k 0}) := by
  refine .trans ?_ ((T.1 f k h ξ).trans (pull θ).exists).symm
  rw [Belongs, a.rank]
  exact exists_congr fun r => .symm ((pull₂ θ θ').exists.trans (exists_congr fun res => .symm (and_congr (artin a t G r {ξ}) (and_congr (R res) (comp_iff θ θ' r res 1)))))

theorem character (χ : CuspidalRepresentation F) : χ.1.1 = 1 ∧ Belongs rec K χ ↔ ∃ η, Transfer.IsBaseChange h (LocalLanglandsTheory.isobaricOfHecke η) {normPower k 0} ∧ χ = d (cf η.cusp one_pos) := by
  have o (η : AutomorphicRepresentationsGL.Hecke f) := (belongs a t G T R (cf η.cusp one_pos)).trans (iff_of_eq (congrArg _ (one_nsmul _)))
  refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨η, x, y⟩ => y ▸ ⟨a.rank _, (o η).2 x⟩⟩
  obtain ⟨ξ, rfl⟩ := d.surjective χ
  obtain ⟨r, -, c, -⟩ := (T.1 f k h ξ).1 ((belongs a t G T R ξ).1 y)
  obtain ⟨η, i⟩ := T.2.1 f ξ _ r ((a.rank ξ).symm.trans x) c
  obtain rfl := Multiset.singleton_inj.1 i
  exact ⟨η, (o η).1 y, rfl⟩

theorem twistInvariant {n x y η} (C : AutomorphicRepresentationsGL.CycExt f k n x y η) (A : Isob f) : IsTwistInvariant rec K (A.map d) ↔ twI η A = A := by
  obtain ⟨b, -, c⟩ := T.2.2 f k n x y η C
  have ⟨u, v⟩ := (character a t G T R _).2 ⟨η, b, rfl⟩
  refine ⟨fun i => ((twist a η A A).1 (i _ u v)).symm, fun i χ u v => ?_⟩
  obtain ⟨χ, w, rfl⟩ := (character a t G T R χ).1 ⟨u, v⟩
  exact (twist a χ A A).2 (c χ A w i).symm

end MainClauses.ArithmeticGeometry.DescentOverNumberFields.Desc
