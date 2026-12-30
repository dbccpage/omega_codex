import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.AllFields.Descent.GaloisConjugation
import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicTensorProduct (CF Isob)
open Model (Has)

theorem map_bijective {α β : Type} (e : α ≃ β) : Function.Bijective (Multiset.map e) :=
  ⟨Multiset.map_injective e.injective, Multiset.map_surjective_of_surjective e.surjective⟩

theorem st_along : St_along := fun a ε rec L k _ K _ _ σ => by
  have p := forms L σ
  choose R c u using fun π : CF k => (p.bijection _).1 π.2 π.f
  have o (π : CF k) := p.cuspidal _ π.2 π.f _ (c π)
  let f (π : CF k) : CuspidalRepresentation K := ⟨⟨π.rk, R π⟩, (o π).cuspidal⟩
  have carries (n h) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (ρ x) : f (AutomorphicTensorProduct.cf π h) = ⟨⟨n, ρ⟩, x⟩ ↔ Model.Carries σ π ρ :=
    ⟨fun e => (show R (AutomorphicTensorProduct.cf π h) = ρ from eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2).subst (motive := Model.Carries σ π) (c (AutomorphicTensorProduct.cf π h)), fun y => Subtype.ext (congrArg (Sigma.mk n) (u (AutomorphicTensorProduct.cf π h) ρ y).symm)⟩
  have bij : Function.Bijective f := by
    refine ⟨?_, fun ⟨⟨n, ρ⟩, x⟩ => ((p.bijection n).2 ρ x).exists.elim fun π y => ⟨_, (carries n x.1 π ρ x).2 y⟩⟩
    rintro ⟨⟨n, π⟩, h⟩ ⟨⟨m, π'⟩, h'⟩ e
    obtain rfl : n = m := congrArg (·.1.1) e
    exact congrArg (AutomorphicTensorProduct.cf · h) (((p.bijection n).2 _ (o (AutomorphicTensorProduct.cf π' h)).cuspidal).unique ((carries n h π _ _).1 e) (c (AutomorphicTensorProduct.cf π' h)))
  have family (n) (ψ : Fam K n) (A : Isob k) : IsFamily rec (A.map f) ψ ↔ Has σ ψ A := by
    have m {r} (b : Fin r → CF k) : (∑ i, ({b i} : Isob k)).map f = ∑ i, {f (b i)} := map_sum (Multiset.mapAddMonoidHom f) _ _
    have s {r} (b : Fin r → CF k) := p.sums r _ (fun i => (b i).2) (fun i => (b i).f) _ n ψ fun i => c (b i)
    constructor
    · rintro ⟨r, π, e, y⟩
      obtain ⟨b, rfl⟩ := bij.2.comp_left π
      obtain rfl := Multiset.map_injective bij.1 (e.trans (m b).symm)
      exact (s b).1 y
    · obtain ⟨r, b, rfl⟩ := Model.exists_sum A
      exact fun y => ⟨r, _, m b, (s b).2 y⟩
  have ten {n n'} {φ : Fam K n} {φ' : Fam K n'} {χ A B Y} (x : Has σ φ A) := (((models.2.2.2.2 a ε rec L).1 k K σ).2.2 n φ A x).1.tensor n' φ' B χ Y
  refine ⟨.ofBijective f bij, p, carries, family, fun _ => rfl, fun π => (o π).unitary, fun π => (o π).satake,
    fun A => ⟨fun ⟨_, _, x, y⟩ => (Model.algebraic_iff transfers_holds.2.1 ((family _ _ A).1 x)).1 y,
      fun y => (p.exist A).elim fun ψ x => ⟨_, ψ, (family _ _ A).2 x, (Model.algebraic_iff transfers_holds.2.1 x).2 y⟩⟩,
    fun A B Y => ⟨fun ⟨_, _, _, _, _, x, y, z, t⟩ => ?_, fun t => ?_⟩⟩
  · have := (ten ((family _ _ A).1 x) ((family _ _ B).1 y) ((family _ _ Y).1 z)).1 t
    exact ⟨this.1, this.2.1, this.2.2⟩
  · obtain ⟨φ, x⟩ := p.exist A
    obtain ⟨φ', y⟩ := p.exist B
    obtain ⟨χ, z⟩ : ∃ χ : Fam K (AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B), Has σ χ Y := ((((FunctorialOperations.products pairs.1 k A).1 B).2 Y).2 t).1 ▸ p.exist Y
    exact ⟨_, _, φ, φ', χ, (family _ _ A).2 x, (family _ _ B).2 y, (family _ _ Y).2 z, (ten x y z).2 ⟨t.1, t.2, t.3⟩⟩

theorem st_sums : St_sums := fun a ε rec L F _ _ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := models.2.2.2.1.1.1 F
  obtain ⟨e, l⟩ := st_along a ε rec L k F σ
  have b := map_bijective e
  have p := l.forms
  have rank (A : Isob k) : ((A.map e).map (·.1.1)).sum = AutomorphicTensorProduct.rank A := congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => l.rank π))
  refine ⟨b.2.forall.2 fun A => ?_, fun n ψ => ⟨(p.isobaric n ψ).2.1.trans (b.existsUnique_iff.trans ?_).symm, b.2.forall.2 fun A x => ?_⟩,
    fun k _ σ => (st_along a ε rec L k F σ).imp fun _ l => l.family, b.2.forall₂.2 fun A B => b.existsUnique_iff.2 ?_⟩
  · rw [rank]
    exact (p.exist A).imp fun ψ => (l.family _ ψ A).2
  · simp only [l.family]
    exact ⟨ExistsUnique.exists, fun ⟨A, x⟩ => ⟨A, x, (p.unique n ψ A x).2.2.1⟩⟩
  · have x := (l.family n ψ A).1 x
    have u := p.unique n ψ A x
    exact ⟨(rank A).trans u.1, fun ψ' => (l.family n ψ' A).trans (u.2.1 ψ'), (p.isobaric n ψ).2.2.trans (.trans ⟨fun ⟨B, y, z⟩ => u.2.2.1 B y ▸ z, fun z => ⟨A, x, z⟩⟩
      (Multiset.forall_mem_map_iff.trans (forall₂_congr fun π _ => l.unitary π)).symm)⟩
  · simp only [l.product]
    exact ((FunctorialOperations.products pairs.1 k A).1 B).1

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
