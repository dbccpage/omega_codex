import Gln.Results.AllFields.Lifts.GaloisHomomorphisms
import Gln.Results.AllFields.BlockLifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model

theorem a_buzzardGee (M : A_models) (H : St_chart) (Ch : A_charts) (Sa : St_satake) : BuzzardGeeStatement := fun a ε rec L F _ _ s E _ _ _ n ℓ _ j ι => by
  obtain ⟨C, j', θ, t, en⟩ := exists_fitted n j
  obtain ⟨c⟩ := nonempty_closure C.k
  obtain ⟨-, -, -, al, -, S, G, -⟩ := lGroups.2
  obtain ⟨onto, S⟩ := S C.k s C.K C.le ℓ c j' ι n
  replace G := G C.k s C.K C.le ℓ c j' ι n
  have R (i) := modelsAdic.2 a ε rec L (E i) ℓ (n i) ι
  have iso (i) (x y : AdicRepresentation (E i) ℓ (n i)) : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic (x.comp (θ i).toMonoidHom) (y.comp (θ i).toMonoidHom) ↔ ∃ T, ∀ g, y g = T * x g * T⁻¹ :=
    exists_congr fun T => ((θ i).surjective.forall (p := fun g => y g = T * x g * T⁻¹)).symm
  have onto (τ) : ∃ ρ : Admissible (PadicAlgCl ℓ) F E n, HasEntries j ρ τ := (onto _).elim fun ρ e => ⟨_, (en ℓ ρ τ).2 e⟩
  have one (ρ : Admissible (PadicAlgCl ℓ) F E n) : ∃! τ, HasEntries j ρ τ := by
    obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
    obtain ⟨τ', e, u⟩ := (S ρ).1
    obtain ⟨τ, rfl⟩ : ∃ τ : ∀ i, AdicRepresentation (E i) ℓ (n i), (fun i => (τ i).comp (θ i).toMonoidHom) = τ' :=
      ⟨fun i => (τ' i).comp (θ i).symm.toMonoidHom, funext fun i => MonoidHom.ext fun g => congrArg (τ' i) ((θ i).symm_apply_apply g)⟩
    exact ⟨τ, (en ℓ ρ τ).2 e, fun τ₁ e₁ => funext fun i => MonoidHom.ext ((θ i).surjective.forall.2 (DFunLike.congr_fun (congrFun (u _ ((en ℓ ρ τ₁).1 e₁)) i)))⟩
  have geo (ρ : Admissible (PadicAlgCl ℓ) F E n) (τ) (e : HasEntries j ρ τ) : IsGeometricLValued ι ρ ↔ ∀ i, Geometric (τ i) ∧ IsSemisimple (τ i) := by
    obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
    exact (C.geometric_iff c ι ρ).trans ((G ρ _ ((en ℓ ρ τ).1 e)).trans (forall_congr' fun i => (good_iff (t i) (τ i)).symm))
  have con (ρ : Admissible (PadicAlgCl ℓ) F E n) (τ) (e : HasEntries j ρ τ) (ρ' τ') (e' : HasEntries j ρ' τ') : IsConjugate ρ.1 ρ'.1 ↔ ∀ i, ∃ T, ∀ g, τ' i g = T * τ i g * T⁻¹ := by
    obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
    obtain ⟨ρ', rfl⟩ := C.push_surjective ρ'
    exact (C.conjugate_iff ρ ρ').trans ((((S ρ).2 _ ((en ℓ ρ τ).1 e)).2 ρ' _ ((en ℓ ρ' τ').1 e')).trans (forall_congr' fun i => iso i _ _))
  refine ⟨⟨onto, fun ρ => ⟨one ρ, fun τ e => ⟨?_, geo ρ τ e, con ρ τ e⟩⟩⟩, fun ψ => ⟨fun h => ?_, fun ⟨ρ, τ, _, co⟩ i => ⟨(co i).2.2.1, ((R i).cuspidal _ _ (co i).1 (co i).2.1 (co i).2.2.1 (co i).2.2.2).1⟩⟩,
    fun ρ => ⟨fun g => ?_, fun ⟨ψ, τ, e, co⟩ => (geo ρ τ e).2 fun i => ⟨(co i).1, (co i).2.1⟩⟩, fun ρ ψ ⟨τ, e, co⟩ => ⟨fun ρ' => ?_, fun ψ' => ⟨fun ⟨τ', e', co'⟩ => ?_, fun ⟨I, q⟩ => ⟨τ, e, fun i =>
      ⟨(co i).1, (co i).2.1, I i, ((R i).form_unique _ _ _ (co i).2.2.1 (I i) (co i).2.2.2).2 (q i)⟩⟩⟩⟩, Sa a ε rec L F s E n ℓ j ι, fun ρ ψ m r χ ⟨τ, e, co⟩ alg => ?_⟩
  · obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
    exact (C.continuous_iff ρ).trans (((S ρ).2 _ ((en ℓ ρ τ).1 e)).1.trans (forall_congr' fun i =>
      ⟨fun h => (h.comp (t i).symm.continuous).congr fun g => congrArg (τ i) ((θ i).apply_symm_apply g), fun h => h.comp (t i).continuous⟩))
  · choose τ x y z using fun i => (R i).galois (ψ i) (h i).1 (h i).2
    exact (onto τ).imp fun ρ e => ⟨τ, e, fun i => ⟨x i, y i, (h i).1, z i⟩⟩
  · obtain ⟨τ, e, -⟩ := one ρ
    have g := (geo ρ τ e).1 g
    choose ψ x y using fun i => (R i).automorphic (τ i) (g i).1 (g i).2
    exact ⟨ψ, τ, e, fun i => ⟨(g i).1, (g i).2, x i, y i⟩⟩
  · have u (i τ') := (R i).representation_unique (τ i) τ' (ψ i) (co i).2.2.1 (co i).1.continuous (co i).2.1
    refine ⟨fun ⟨τ', e', co'⟩ => (con ρ τ e ρ' τ' e').2 fun i => (u i _ (co' i).1.continuous (co' i).2.1 (co i).2.2.2).1 (co' i).2.2.2, fun q => ?_⟩
    obtain ⟨τ', e', -⟩ := one ρ'
    refine ⟨τ', e', fun i => ?_⟩
    have q := (con ρ τ e ρ' τ' e').1 q i
    obtain ⟨x, y⟩ := (good_iff (t i) (τ i)).1 ⟨(co i).1, (co i).2.1⟩
    obtain ⟨x, y⟩ := (good_iff (t i) (τ' i)).2 (LGroupGaloisRepresentations.of_isomorphic ((iso i _ _).2 q) x y)
    exact ⟨x, y, (co i).2.2.1, (u i _ x.continuous y (co i).2.2.2).2 q⟩
  · obtain rfl := (one ρ).unique e e'
    exact ⟨fun i => (co' i).2.2.1, fun i => ((R i).form_unique _ _ _ (co i).2.2.1 (co' i).2.2.1 (co i).2.2.2).1 (co' i).2.2.2⟩
  · obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
    obtain ⟨A, h, att⟩ := attached_of L M t ((en ℓ ρ τ).1 e) co
    obtain ⟨-, -, -, at', -, fu⟩ := BlockLifts.result
    obtain ⟨P⟩ := ((at' C.k s C.K C.le ℓ c j' ι A n).1 ρ att).1
    obtain ⟨hol, alg', -⟩ := ((H a ε rec L F s E n).2.2 C).2.2 m r
    have lift := (fu C.k s C.K C.le ℓ c j' ι A n P ρ att m _ (alg'.1 alg)).1
    have key (Y) (p : Has C.σ χ Y) := (M a ε rec L F _ _ _ _ _ p).galois ℓ ι (composite r ι (C.push ρ)) _ c (C.isTransport c)
    rw [C.composite_push] at key
    refine .trans ⟨fun x => ?_, fun ⟨Y, p, q⟩ => (key Y p).2 ((lift Y).2 q)⟩
      (((Ch a ε rec L F s E n).2 C m r).2 ψ A P χ (hol.2 ((al C.k s C.K C.le n m _).1 (alg'.1 alg))) h).symm
    exact (((s_forms inputs a ε rec L _ _ C.σ).isobaric _ χ).2.1.1 x.2.2.1).imp fun Y p => ⟨p, (lift Y).1 ((key Y p).1 x)⟩

end SectionsAndComplements.Close.FunctorialLifts
