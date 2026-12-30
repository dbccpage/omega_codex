import Gln.Results.AllFields.Descent.DescentOnModels
import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentMain
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.Main

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open AutomorphicTensorProduct (cf twI)
open Desc

theorem st_descent : St_descent := fun A M P G T x ε rec L F _ _ K _ _ _ => by
  obtain ⟨-, ⟨-, -, bc, ai, -, -, cu, -, ga, -, de, -⟩, ⟨-, -, -, -, -, -, -, -, -, re, -⟩, ext, cy, cl, -⟩ := descents
  have fo := Formal.result.2.2.2.2.2.1
  obtain ⟨f, k, _, _, h, s, σ, c⟩ := models.2.2.2.1.1.2 F K
  obtain ⟨d, a⟩ := A x ε rec L f F s
  obtain ⟨e, b⟩ := A x ε rec L k K σ
  have m := M x ε rec L f k F K h s σ c d e a b
  obtain ⟨θ, t⟩ := Model.exists_transport s
  obtain ⟨θ', t'⟩ := Model.exists_transport σ
  obtain ⟨N, R⟩ := P f k F K h s σ c
  have R := R θ θ' t t'
  have D := (bij d).2
  have E := (bij e).2
  have bel := belongs a t G T R
  refine ⟨⟨D.forall.2 fun A => (bij e).existsUnique_iff.2 ((existsUnique_congr (m.baseChange A)).2 (bc f k h A).1),
      E.forall.2 fun B => (bij d).existsUnique_iff.2 ((existsUnique_congr (m.induction B)).2 (ai f k h B).1), fun g => E.forall.2 fun B => ?_,
      (exists_congr R).2 ((pull₂ θ θ').exists.1 (System.exists_restriction h))⟩,
    D.forall.2 fun A => E.forall.2 fun B r => ?_,
    ⟨D.forall₂.2 fun A X => E.forall.2 fun B => ?_, E.forall₂.2 fun B X => D.forall.2 fun A => ?_⟩,
    fun B n ψ f k _ _ h s σ B₀ D l r c u i j w y z => ?_, E.forall.2 fun B ℓ n _ ι ψ τ res r i g u w => ?_, fun g y => ?_,
    fun g => e.surjective.forall.2 fun π => ?_, fun g => e.surjective.forall.2 fun π i => ?_⟩
  · obtain ⟨u, -, j⟩ := m.conjugate
    exact ⟨(BaseChangeAndInduction.cjI (u g).toRingEquiv B).map e, by simp only [BaseChangeAndInduction.cjI, Multiset.card_map], E.forall.2 fun B' => (j g B B').trans (bij e).1.eq_iff.symm⟩
  · rw [m.baseChange] at r
    rw [invariant m, unitary a, unitary b, a.algebraic, b.algebraic]
    exact ⟨(ga f k h).2.1 A B r, ⟨(((bc f k h A).2 B).2 r).2, ((ext f k h B).1 A r).1⟩, ((ext f k h B).1 A r).2⟩
  · rw [unitary a, m.baseChange, m.induction, Multiset.card_map, single]
    exact (cu f k h).1 A X B
  · rw [unitary b, m.baseChange, m.induction, Multiset.card_map, single]
    exact (cu f k h).2 B X A
  · obtain ⟨d, a⟩ := A x ε rec L f F s
    obtain ⟨e, b⟩ := A x ε rec L k K σ
    obtain ⟨B, rfl⟩ := (bij e).2 B
    obtain rfl := (b.forms.unique n ψ B₀ j).2.2.1 B ((b.family n ψ B).1 i)
    exact (up (M x ε rec L f k F K h s σ c d e a b) B).trans ((ext f k h B).2.1 D w l r ((unitary b B).1 u) y z)
  · obtain ⟨i'⟩ := (fo f).1
    obtain ⟨j⟩ := (fo k).1
    have q := corresponds b t' j i g u w
    obtain ⟨y, z⟩ := (ext f k h B).2.2 j ℓ n ι _ _ ((R res).1 r) q
    refine ⟨(up m B).trans (y.trans ((pull θ).exists.trans (exists_congr fun ρ => (comp_iff θ θ' ρ res τ).symm))), fun ρ o => ?_⟩
    rw [comp_iff θ θ'] at o
    obtain ⟨y, z⟩ := z _ o
    have y := (Model.geometric_iff t).2 ⟨y.1, y.2, y.3⟩
    have z := (Model.semisimple_iff θ ρ).1.1 z
    exact ⟨y, z, D.forall.2 fun A φ p v => (m.baseChange A B).2
      ((((re f i' ℓ n ι _ A (corresponds a t i' p y z v) k j h).2 _ ((R res).1 r)).1 B).1 (o ▸ q))⟩
  · obtain ⟨n, x, y, η, C⟩ := (N g).2 y
    obtain ⟨-, ⟨u, v, rfl⟩, -⟩ := T.2.2 f k n x y η C
    have w := twistInvariant a t G T R C
    refine ⟨E.forall.2 fun B => (up m B).trans (.trans ⟨fun ⟨A, r⟩ => (ga f k h).2.1 A B r, fun i => ((cy f k n x _ η C).1 B).2 (i u v)⟩ (invariant m B).symm),
      D.forall.2 fun A => E.exists.trans ((exists_congr fun B => m.induction B A).trans (((cy f k n x _ η C).2 A).trans (w A).symm)),
      e.surjective.forall.2 fun π o i => ?_, d.surjective.forall.2 fun τ o i => ?_⟩
    · obtain ⟨τ, p, q⟩ := ((de f k n x _ η C).1 π ((b.unitary π).1 o)).2 (singleton_cuspidal_eq_iff.1 ((invariant m {π}).1 i u v))
      exact ⟨d τ, (a.unitary τ).2 p, (m.baseChange {τ} {π}).2 q⟩
    · obtain ⟨π, p, q⟩ := ((de f k n x _ η C).2 τ ((a.unitary τ).1 o)).2 (singleton_cuspidal_eq_iff.1 ((w {τ}).1 i))
      exact ⟨e π, (b.unitary π).2 p, (m.induction {π} {τ}).2 q⟩
  · intro O
    obtain ⟨⟨τ, B, r, i⟩, y, z⟩ := cl f k h (N g).1 π
    obtain ⟨u, v, j⟩ := m.conjugate
    generalize o : (Transfer.aut h).image (fun σ => cf (π.f.cj σ.toRingEquiv) π.2) = O₀ at y
    have l (π') : e π' ∈ O ↔ π' ∈ O₀ := by
      rw [← o, Finset.mem_image]
      refine (exists_congr fun g => (j g {π} {π'}).trans (Multiset.singleton_inj.trans eq_comm)).trans ⟨fun ⟨g, p⟩ => ⟨_, v.le ⟨g, rfl⟩, p⟩, fun ⟨w, p, q⟩ => ?_⟩
      obtain ⟨g, rfl⟩ := v.ge p
      exact ⟨g, q⟩
    have o : O = e '' O₀ := Set.ext (e.surjective.forall.2 fun π' => (l π').trans e.injective.mem_set_image.symm)
    have mem {B} := Multiset.mem_map_of_injective (a := π) (s := B) e.injective
    refine ⟨o ▸ O₀.finite_toSet.image e, ⟨d τ, _, (m.baseChange {τ} B).2 r, mem.2 i⟩, d.surjective.forall.2 fun τ => E.forall.2 fun B => D.forall.2 fun A r i => ?_,
      d.surjective.forall.2 fun τ r => ?_⟩
    · obtain ⟨y, z⟩ := y τ B A ((m.baseChange {τ} B).1 r) ((m.induction {π} A).1 i)
      have n := Multiset.count_map_eq_count' e B e.injective
      refine ⟨(n π).trans (y.trans (Multiset.count_map_eq_count' d A d.injective τ).symm), fun p => ⟨e.surjective.forall.2 fun π' => ?_, ?_⟩⟩
      · rw [n, n, congrArg (Multiset.count π') (z (mem.1 p)).1, Multiset.count_nsmul, Multiset.count_eq_of_nodup O₀.nodup]
        simp [l]
      · rw [n, o, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset, ← Model.degree h s σ]
        exact (z (mem.1 p)).2
    · obtain ⟨y, z⟩ := z τ ((m.baseChange {τ} {π}).1 r)
      refine ⟨d.surjective.forall.2 fun ξ p => ?_, d.surjective.forall.2 fun τ' => E.forall.2 fun B r => ?_⟩
      · obtain ⟨τ', q⟩ := y ξ ((bel ξ).1 p)
        exact ⟨d τ', (a.product {τ} {ξ} {τ'}).2 q⟩
      obtain ⟨y, z⟩ := z τ' B ((m.baseChange {τ'} B).1 r)
      refine ⟨mem.trans (y.trans (d.existsUnique_congr fun ξ => (and_congr (bel ξ) (a.product {τ} {ξ} {τ'})).symm)),
        ((bij e).1.eq_iff (b := {π})).trans (z.trans ⟨fun ⟨χ, p, q⟩ => ⟨_, and_assoc.1 ⟨(character a t G T R _).2 ⟨χ, p, rfl⟩, (twist a χ {τ} {τ'}).2 q⟩⟩, fun ⟨χ, p, q, w⟩ => ?_⟩)⟩
      obtain ⟨η, n, rfl⟩ := (character a t G T R χ).1 ⟨p, q⟩
      exact ⟨η, n, (twist a η {τ} {τ'}).1 w⟩
  · obtain ⟨χ, τ, o, j, p, q, r⟩ := twistedDescent.2.2.2 f k h (N g).1 π fun u v => singleton_cuspidal_eq_iff.1 ((invariant m {π}).1 i u v)
    obtain ⟨ρ, w⟩ := (pull θ').exists.1 (((fo k).2.2.2 χ).1 o)
    exact ⟨e (cf χ.cusp one_pos), e (cf (π.f.tw χ) π.2), ρ, d τ, (artin b t' G ρ (LocalLanglandsTheory.isobaricOfHecke χ)).2 w, (invariant m (LocalLanglandsTheory.isobaricOfHecke χ)).2 fun u v => (singleton_cuspidal_eq_iff (π := cf χ.cusp one_pos)).2 (j u v),
      (a.rank τ).trans (p.trans (b.rank π).symm), fun u => (a.unitary τ).2 (q ((b.unitary π).1 u)), (twist b χ {π} (twI χ {π})).2 rfl, (m.baseChange {τ} (twI χ {π})).2 r⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
