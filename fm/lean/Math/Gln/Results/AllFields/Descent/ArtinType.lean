import Gln.Results.AllFields.Descent.GaloisArtinRepresentations
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.SerreFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (CF Isob)
open Model Field.Galois

theorem trivial_on_inertia {K M H : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M] [Group H] (f : Gal(M/K) →* H) {P Q : Ideal (𝓞 M)}
    (p : P.IsMaximal) (q : Q.IsMaximal) (e : P.under (𝓞 K) = Q.under (𝓞 K)) (h : ∀ g ∈ P.inertia Gal(M/K), f g = 1) : ∀ g ∈ Q.inertia Gal(M/K), f g = 1 := by
  obtain ⟨s, rfl⟩ := (ArtinSatoTate.profiniteHilbertTheory_holds K M P p.isPrime).1 Q q.isPrime e
  rw [Ideal.inertia_smul]
  rintro _ ⟨g, m, rfl⟩
  show f (s * g * s⁻¹) = 1
  rw [map_mul, map_mul, h g m, mul_one, map_inv, mul_inv_cancel]

variable {rec : LocalCorrespondence.Rec} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {e : CF k ≃ CuspidalRepresentation F} {A : Isob k}

theorem spherical_iff {θ} {n : ℕ} {r : Galois F ℂ n} (T : IsTransport σ θ) (c : Formal.Corresponds (r.comp θ.toMonoidHom) A) {v} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))}
    (m : 𝔓.IsMaximal) (o : 𝔓.LiesOver v.asIdeal) : AutomorphicTensorProduct.SphI A (plE σ v) ↔ ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), r g = 1 := by
  obtain ⟨i⟩ := Formal.nonempty_move k
  obtain ⟨𝔔, m', o', p⟩ := Field.Galois.Along.prime (chart_trans i T) (mem_plE σ v) m o
  have := Formal.galois k
  let x := WeilDeligneTheory.ptV k (plE σ v)
  let s := r.comp (i.autCongr.trans θ).toMonoidHom
  have u : x.P.under (𝓞 k) = 𝔔.under (𝓞 k) := x.ov.trans o'.over
  refine (Formal.unramified_iff Formal.inputs c i _).trans (.trans (.trans ?_ ⟨trivial_on_inertia s x.max m' u, trivial_on_inertia s m' x.max u.symm⟩)
    ((i.autCongr.trans θ).surjective.forall.trans (forall_congr' fun g => imp_congr_left (p.inertia g))).symm)
  exact (k.fixingSubgroupEquiv.surjective.forall.trans (forall_congr' fun g => imp_congr_left (and_iff_left g.2).symm)).symm

theorem Along.satake_sum (l : Along rec σ e) {v} {a : CuspidalRepresentation F → Multiset ℂ} (s : ∀ π ∈ A.map e, π.1.2.HasSatakeParameters v (a π)) :
    AutomorphicTensorProduct.SphI A (plE σ v) ∧ AutomorphicTensorProduct.satI A (plE σ v) = (A.map e).bind a :=
  have s π m := (l.satake π v _).1 (s _ (Multiset.mem_map_of_mem e m))
  ⟨fun π m => (s π m).1, (Multiset.bind_congr fun π m => (s π m).2).trans (Multiset.bind_map ..).symm⟩

theorem st_artin : St_artin := by
  intro along G x ε rec L F _ _
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  obtain ⟨θ, T⟩ := exists_transport σ
  obtain ⟨e, l⟩ := along x ε rec L k F σ
  obtain ⟨i⟩ := Formal.nonempty_move k
  have G {n r ψ A} := G k F σ θ n r ψ A T
  have onto := Multiset.map_surjective_of_surjective e.surjective
  refine ⟨fun n r A v 𝔓 ⟨c, φ, f, y⟩ m o => ?_, fun n ψ A f u o => ?_, fun ℓ n _ ι => ⟨fun r c => ?_, fun τ ψ g s I m => ?_⟩⟩
  · obtain ⟨A, rfl⟩ := onto A
    have C := (G ((l.family n φ A).1 f)).1 ⟨c, y⟩
    refine ⟨.trans (Multiset.forall_mem_map_iff.trans (forall₂_congr fun π _ => ?_)) (spherical_iff T C m o), fun a g s fr => ?_⟩
    · exact ⟨fun ⟨a, s⟩ => ((l.satake π v a).1 s).1, fun s => ⟨_, (l.satake π v _).2 ⟨s, rfl⟩⟩⟩
    · obtain ⟨g, rfl⟩ := θ.surjective g
      obtain ⟨𝔔, m', o', p⟩ := Field.Galois.Along.prime T (mem_plE σ v) m o
      rw [← map_inv, ← (l.satake_sum s).2]
      exact C.frobenius _ (l.satake_sum s).1 𝔔 m' o' g (by rw [absNorm_plE]; exact (p g _).1 fr)
  · obtain ⟨A, rfl⟩ := onto A
    have h := (l.family n ψ A).1 f
    obtain ⟨M, pos, z⟩ := artin_correspondence_holds.2.2.2.2.2.2.1 k A (fun π m => (l.unitary π).1 (u _ (Multiset.mem_map_of_mem e m))) (artinType_of inputs h o)
    refine ⟨M, pos, fun v => ⟨fun a s => (l.satake_sum s).2 ▸ (z _).1 (l.satake_sum s).1, (z (plE σ v)).2.imp fun b y => ⟨y.1, fun X s => ?_⟩⟩⟩
    rw [((((models.2.2.2.2 x ε rec L).1 k F σ).2.2 n ψ A h).1.finite X v).1, y.2, absNorm_plE]
  · have c' : Continuous (r.comp θ.toMonoidHom) := c.comp T.continuous
    obtain ⟨B, C⟩ := Formal.exists_sum Formal.inputs c'
    have O := C.adic i Formal.inputs ι
    refine ⟨(geometric_iff T).2 ⟨O.geometric.1, O.geometric.2, O.geometric.3⟩, (semisimple_iff θ _).1.1 O.semisimple, fun ψ I => ?_⟩
    obtain ⟨A, h⟩ := (l.forms.isobaric n ψ).2.1.1 I
    rw [matching_iff T h]
    exact (and_iff_right c).symm.trans ((G h).trans ((Formal.iff_weak Formal.inputs c').trans (Formal.matches_iff (ρ := r.comp θ.toMonoidHom) ι).symm))
  · obtain ⟨A, h⟩ := (l.forms.isobaric n ψ).2.1.1 I
    have g := (geometric_iff T).1 g
    have t := (Formal.adic_main Formal.inputs k i ℓ n ι A).2 _
      ((((Formal.result.2.1 k i ℓ ι).2 n _ ⟨g.1, g.2, g.3⟩ ((semisimple_iff θ τ).1.2 s)).2 A).2 ((matching_iff T h).1 m))
    have two : (∃ r : Galois F ℂ n, τ = (GeneralLinearGroup.map ι.symm.toRingHom).comp r ∧ Continuous r ∧ ψ.Gal r) ↔
        ∃ ρ, τ.comp θ.toMonoidHom = Formal.adicRepOfComplex ρ ι ∧ Formal.Corresponds ρ A := by
      refine ⟨fun ⟨r, z, y⟩ => ⟨r.comp θ.toMonoidHom, congrArg (·.comp θ.toMonoidHom) z, (G h).1 y⟩, fun ⟨ρ, z, y⟩ => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r : Galois F ℂ n, r.comp θ.toMonoidHom = ρ := ⟨ρ.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (θ.symm_apply_apply g)⟩
      exact ⟨r, MonoidHom.ext (θ.surjective.forall.2 (DFunLike.congr_fun z)), (G h).2 y⟩
    obtain ⟨J, -, c⟩ := chart_trans i T
    have four : (∀ e, FunctorialOperations.Weights i (τ.comp θ.toMonoidHom) e (Multiset.replicate n 0)) ↔ ∀ e, Field.HasWeights τ e (Multiset.replicate n 0) :=
      (comp_surjective J).forall.trans (forall_congr' fun e => (hasWeights_comp (ρ := τ) c e _).symm)
    tfae_have 1 → 2 := fun ⟨u, o⟩ =>
      let ⟨B, b, u⟩ := (l.forms.isobaric n ψ).2.2.1 u
      two.2 ((t.out 1 2).1 (And.intro (show AutomorphicTensorProduct.Unit A from (l.forms.unique n ψ A h).2.2.1 B b ▸ u) (artinType_of inputs h o)))
    tfae_have 2 → 1 := fun ⟨_, _, y⟩ => ⟨(l.forms.isobaric n ψ).2.2.2 ⟨A, h, ((G h).1 y).type.1⟩, trivial_of_gal y.2⟩
    tfae_have 2 ↔ 3 := two.trans ((t.out 2 3).trans (iff_of_eq (congrArg Set.Finite (θ.surjective.range_comp τ))))
    tfae_have 2 ↔ 4 := two.trans ((t.out 2 4).trans four)
    tfae_finish

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
