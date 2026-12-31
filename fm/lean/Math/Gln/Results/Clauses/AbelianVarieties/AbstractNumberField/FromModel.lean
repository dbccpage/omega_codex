import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Statement
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.GaloisFormTransport
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Assembly
import Gln.Results.Clauses.AbelianVarieties.Modularity.CuspForms
import Gln.Results.Clauses.AbelianVarieties.Modularity.GaloisForm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

namespace MainClauses.ArithmeticGeometry.Field
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Tate Constituent GaloisGroup)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Matching Has IsTransport)
open AbelianModularity (IsTate motivic cohomology)

def St_weights : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) θ, IsChart σ θ → ∀ (ℓ r : ℕ) [Fact ℓ.Prime]
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (p : Multiset ℤ → Prop), (∀ e h, HasWeights ρ e h → p h) ↔ ∀ e h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (ρ.comp θ.toMonoidHom) e h → p h

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {n : ℕ} {ψ : Fam F n} {A : AutomorphicTensorProduct.Isob k}

open AutomorphicRepresentationsGL LocalLanglandsTheory in
theorem weights_iff (h : Has σ ψ A) : HasWeightsZeroOne ψ ↔ ∀ π ∈ A, ∀ τ, ∀ z ∈ π.f.inf τ, z = 0 ∨ z = -1 := by
  have w (τ l u) : CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ ↔ (l, u) ∈ BaseChangeAndInduction.pE A (τ.comp σ.toRingHom) := by
    have d := CompletedLFunctionTheory.dA CompletedLFunctionTheory.coord CompletedLFunctionTheory.coordW F τ n (ψ.inf τ)
    have i : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      (ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm
    rw [← Model.atEm_family transfers_holds.2.1]
    by_cases c : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · rw [AdmissibleField.In.atEm, dite_eq_left c]
      exact (d.1 (i.2 c) _ ((h.2 τ).1 c)).2.2 l u
    · exact (d.2 (mt i.1 c) _ ((h.2 τ).2 c)).2.2 l u
  refine ⟨fun a π m s z hz => ?_, fun a τ l u x => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : F →+* ℂ, τ.comp σ.toRingHom = s := ⟨s.comp σ.symm.toRingHom, RingHom.ext fun x => congrArg s (σ.symm_apply_apply x)⟩
    rw [Inf.inf_eq] at hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    exact a τ b.1 b.2 ((w τ _ _).2 (Multiset.mem_bind.2 ⟨π, m, hb⟩))
  · obtain ⟨π, m, hb⟩ := Multiset.mem_bind.1 ((w τ l u).1 x)
    exact a π m (τ.comp σ.toRingHom) _ (by rw [Inf.inf_eq]; exact Multiset.mem_map.2 ⟨_, hb, rfl⟩)

theorem weights_motivic {π} (h : Has σ ψ {motivic π}) (b : AbelianModularity.IsWeightOne π) : HasWeightsZeroOne ψ := (weights_iff h).2 fun ρ m τ z hz => by
  obtain rfl := Multiset.mem_singleton.1 m
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (AbelianModularity.inf_motivic π τ ▸ hz)
  rcases b.2 τ y hy with rfl | rfl
  · exact .inl (by norm_num)
  · exact .inr (by norm_num)

omit [NumberField F] [NumberField k] in
theorem centre_eq {P' : Pair k ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) : P'.E = P.E :=
  l.elim fun l e => congrArg Subfield.closure ((l.centre.surjective.range_comp P'.φ).symm.trans (congrArg Set.range (funext e)))

omit [NumberField F] [NumberField k] in
theorem cohomology_eq {ℓ : ℕ} [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (ρ : GaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)) :
    cohomology c (ρ.comp (c.autCongr.symm.trans θ).toMonoidHom) = (dual ρ).comp θ.toMonoidHom :=
  MonoidHom.ext fun g => congrArg (fun x => dual ρ (θ x)) (c.autCongr.symm_apply_apply g)

theorem constituent_iff {ℓ d : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) {θ} (t : IsTransport σ θ) {P' : Pair k ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) (s : Rep F ℓ n) :
    Constituent P.A (fun e => ι.symm (P.φ e)) d s ↔ Constituent P'.A (fun e => ι.symm (P'.φ e)) d (pull t s) :=
  have l : PairLink σ (AbelianModularity.conjugate P' (ι.symm.toRingHom.comp P'.E.subtype)) (AbelianModularity.conjugate P (ι.symm.toRingHom.comp P.E.subtype)) :=
    l.imp fun _ h e => congrArg ι.symm (h e)
  ⟨PairLink.constituent (fun _ => rfl) t l, PairLink.constituent (pull_symm t) t.symm l.symm⟩

theorem pull_surjective {ℓ : ℕ} [Fact ℓ.Prime] {θ} (t : IsTransport σ θ) (s : Rep k ℓ n) : ∃ s', pull t s' = s :=
  ⟨pull t.symm s, ContinuousMonoidHom.ext fun g => congrArg s (θ.symm_apply_apply g)⟩

variable (H : HasseWeilTransportHypotheses) (G : St_galois) (T : St_factors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (t : IsChart σ θ) (c : Qb ≃ₐ[k] AlgebraicClosure k)

include G T in
theorem weightOne {E : Type} [Field E] {τ : E →+* ℂ} {D : Factors F} {U} (l : AbelianModularity.IsLFunction (n := n) τ A U (D.along σ)) (main : IsLFunction ε rec 1 ψ D 0) (s : D.Symmetric 1) :
    IsWeightOne ε rec τ ψ D := by
  refine ⟨main, fun e => ?_, ?_, fun v => ?_⟩
  · rw [show D.hodge e = (D.along σ).hodge (e.comp σ.toRingHom) from congrArg D.hodge (RingHom.ext fun x => (congrArg e (σ.apply_symm_apply x)).symm)]
    exact l.hodge _
  · rw [← (((T F k σ).2 D 1).1 s).1, ← (LinearEquiv.ofBijective σ.toRingHom.toRatAlgHom.toLinearMap σ.bijective).finrank_eq]
    exact l.gamma
  · rw [← ((G F k σ).1 v).1, show D.linv v = (D.along σ).linv (plE σ v) from (congrArg D.linv ((plE σ).symm_apply_apply v)).symm]
    exact ⟨l.main.euler _, l.euler _⟩

include H G T L t in
theorem side {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ} {E : Type} [Field E] {τ : E →+* ℂ} {D : Factors F} {U} (h : Has σ ψ A)
    (l : AbelianModularity.IsLFunction (n := n) τ A U (D.along σ)) (g : AbelianModularity.IsGaloisSide A U (D.along σ) c ι (MonoidHom.comp ρ θ.toMonoidHom)) :
    IsWeightOne ε rec τ ψ D ∧ IsGaloisSide rec 1 ψ D 0 ι ρ :=
  have x := core H G T L t c h g.main.geometric g.main.compatible g.main.factors l.main.completed
  ⟨weightOne G T l x.1 ((x.2.factors D).2 rfl).1.symm, x.2⟩

include G t in
theorem semisimplification_iff {ℓ : ℕ} [Fact ℓ.Prime] (ρ R : GaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)) :
    ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification ρ R ↔ ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (ρ.comp θ.toMonoidHom) (R.comp θ.toMonoidHom) :=
  and_congr (((G F k σ).2.2.2.2 θ t).2.2 ℓ n R).1 (and_congr θ.surjective.forall (Model.semisimple_iff θ R).1.symm)

include H G T L t c in
theorem belongs {P' : Pair k ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) {π} (b : AbelianModularity.AtEveryPlace P' π) (h : Has σ ψ {motivic π}) : Belongs ε rec P ψ := by
  obtain rfl : π.rk = n := .trans ((congrArg Multiset.sum (Multiset.map_singleton ..)).trans (Multiset.sum_singleton _)).symm ((forms H L σ).unique n ψ _ h).1
  have tr := ((G F k σ).2.2.2.2 θ t).1 c
  obtain ⟨U, D, x, -, all⟩ := b
  obtain ⟨D, rfl⟩ := (T F k σ).1.2 D
  have each (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) : ∃ d, (∃ s : Rep F ℓ π.rk, Constituent P.A (fun e => ι.symm (P.φ e)) d s) ∧
      (∀ n' d' (s : Rep F ℓ n'), Constituent P.A (fun e => ι.symm (P.φ e)) d' s → n' = π.rk ∧ d' = d) ∧
      ∀ s : Rep F ℓ π.rk, Constituent P.A (fun e => ι.symm (P.φ e)) d s → IsWeightOne ε rec P'.E.subtype ψ D ∧ IsGaloisSide rec 1 ψ D 0 ι (dual s.toMonoidHom) := by
    obtain ⟨d, ⟨s, y⟩, u, z⟩ := all ℓ ι
    obtain ⟨s, rfl⟩ := pull_surjective tr s
    exact ⟨d, ⟨s, (constituent_iff ι tr l s).2 y⟩, fun n' d' s q => u n' d' _ ((constituent_iff ι tr l s).1 q),
      fun s q => side H G T L t c h x (cohomology_eq (θ := θ) c s.toMonoidHom ▸ (z c _ ((constituent_iff ι tr l s).1 q)).1)⟩
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨d, ⟨s, y⟩, -, z⟩ := each 2 ι₀
  refine ⟨((forms H L σ).unique _ ψ _ h).2.2.2.1 rfl, D, ?_, fun ℓ _ ι => (each ℓ ι).imp fun d q => ⟨q.1, q.2.1, fun s y => (q.2.2 s y).2⟩⟩
  rw [← centre_eq l]
  exact (z s y).1

include H G L t c in
theorem has_of_belongs {P' : Pair k ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) {π} (b : AbelianModularity.AtEveryPlace P' π) (h : Belongs ε rec P ψ) : Has σ ψ {motivic π} := by
  have tr := ((G F k σ).2.2.2.2 θ t).1 c
  obtain ⟨-, D, -, all⟩ := h
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨d, ⟨s, y⟩, -, z⟩ := all 2 ι
  obtain ⟨B, q⟩ := (z s y).models k σ θ t
  have m := (matching_iff G t c q.has).1 (((z s y).matching ψ (((forms H L σ).isobaric n ψ).2.1.2 ⟨B, q.has⟩)).2 ((((forms H L σ).unique n ψ B q.has).2.1 ψ).1 q.has))
  have m' := (AbelianModularity.Galois.matches_of c ι b).2 _ _ _ ((constituent_iff ι tr l s).1 y)
  rw [show dual (pull tr s).toMonoidHom = ((dual s.toMonoidHom).comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom from MonoidHom.ext fun _ => rfl] at m'
  obtain rfl := IsobaricReciprocityDirectSums.form_unique m m'
  exact q.has

variable (R : AbelianModularity.Result) (F)

include H G T L R in
theorem modularity : Modularity ε rec F := fun X => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have tr := ((G F k σ).2.2.2.2 θ t).1 c
  obtain ⟨X', dim, tate⟩ := abelian_move σ _ tr X
  obtain ⟨g, B, U, D, M⟩ := R.modularity k X'
  obtain ⟨D, rfl⟩ := (T F k σ).1.2 D
  have move {ℓ N : ℕ} [Fact ℓ.Prime] {ρ : GaloisGroup F →* GL (Fin N) (PadicAlgCl ℓ)} : IsTate X ρ → IsTate X' (ρ.comp (c.autCongr.symm.trans θ).toMonoidHom) := fun ⟨S, e, x⟩ => by
    obtain ⟨S', e', y⟩ := (tate ℓ).1 S
    exact ⟨S', e'.trans e, fun g => (x _).trans (by rw [y]; rfl)⟩
  have ex (ℓ : ℕ) [Fact ℓ.Prime] : (∃ ρ : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ), IsTate X ρ) ∧ ∀ S : Tate ℓ X, S.N = 2 * g := by
    have rank (S : Tate ℓ X) : S.N = 2 * g := ((tate ℓ).1 S).elim fun S' ⟨e, _⟩ => e.symm.trans ((M.tate ℓ).2 S')
    obtain ⟨_, S', -⟩ := (M.tate ℓ).1
    obtain ⟨S, -⟩ := (tate ℓ).2 S'
    refine ⟨?_, rank⟩
    rw [← rank S]
    exact ⟨(Matrix.GeneralLinearGroup.map (algebraMap _ _)).comp S.ρ, S, rfl, fun _ => rfl⟩
  have semi {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) {ρ : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ)} (x : IsTate X ρ) : ∃ Q, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (dual ρ) Q := by
    obtain ⟨Q, y⟩ := (M.galois ℓ c ι _ (move x)).2.1
    obtain ⟨Q, rfl⟩ : ∃ Q' : _ →* _, Q'.comp θ.toMonoidHom = Q := ⟨Q.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg Q (θ.symm_apply_apply g)⟩
    exact ⟨Q, (semisimplification_iff G t _ _).2 (cohomology_eq (θ := θ) c ρ ▸ y)⟩
  have gal {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) {ρ Q : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ)} (x : IsTate X ρ) (y : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (dual ρ) Q) :=
    (M.galois ℓ c ι _ (move x)).2.2 _ ((cohomology_eq (θ := θ) c ρ).symm ▸ (semisimplification_iff G t _ _).1 y)
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ρ₀, x₀⟩ := (ex 2).1
  obtain ⟨Q₀, y₀⟩ := semi ι₀ x₀
  obtain ⟨ψ, h⟩ := exists_family H L σ (gal ι₀ x₀ y₀).main.compatible.rank
  obtain ⟨one, s₀⟩ := side H G T L t c h M.main (gal ι₀ x₀ y₀)
  refine ⟨g, ψ, D, dim.symm.trans M.dimension, one, fun τ => (congrArg D.hodge (RingHom.ext fun x => (congrArg τ (σ.apply_symm_apply x)).symm)).trans (M.hodge (τ.comp σ.toRingHom)),
    ?_, ex, fun ℓ _ ι ρ x => ⟨(matching_iff G t c h).2 (by rw [← comp_eq, ← dual_comp]; exact ((M.galois ℓ c ι _ (move x)).1 B).2 rfl), semi ι x, fun Q y => (side H G T L t c h M.main (gal ι x y)).2,
      fun p => (semisimplification_iff G t _ _).2 (cohomology_eq (θ := θ) c ρ ▸ R.semisimple p k X' ℓ c _ _ (move x))⟩⟩
  obtain ⟨C, η, Λ, x, y⟩ := M.equation
  exact ⟨C, η, Λ, ((((T F k σ).2 D 1).1 ((s₀.factors D).2 rfl).1.symm).2.2 _ C η Λ).1 x, y⟩

include H G T L R in
theorem pairs (aut : ∀ (k : Fld) [NumberField k] (P : Pair k ℂ), ∃ π, AbelianModularity.Belongs P π ∧ ∀ P', AbelianModularity.Belongs P' π ↔ P.Isogenous P') : Pairs ε rec F := fun P => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨P₀, l⟩ := exists_pairLink σ P
  obtain ⟨π, b, iso⟩ := aut k P₀
  obtain ⟨ψ, h⟩ := (forms H L σ).exist {motivic π}
  have e := (R.pairs k P₀ π b).2.1
  have u := (forms H L σ).unique _ ψ _ h
  refine ⟨?_, _, ψ, belongs H G T L t c l e h, weights_motivic h b.1,
    fun ψ' => .trans ⟨has_of_belongs H G L t c l e, belongs H G T L t c l e⟩ (u.2.1 ψ'), fun P' => ?_⟩
  · rw [← centre_eq l]
    exact (R.pairs k P₀ π b).1
  · obtain ⟨P₁, l'⟩ := exists_pairLink σ P'
    refine ⟨fun x => l.symm.isogenous l'.symm ((iso P₁).1 ?_), fun x => belongs H G T L t c l' (R.pairs k P₁ π ((iso P₁).2 (l.isogenous l' x))).2.1 h⟩
    obtain ⟨π', b', -⟩ := aut k P₁
    exact AbelianModularity.motivic_injective (Multiset.singleton_inj.1 (u.2.2.1 _ (has_of_belongs H G L t c l' (R.pairs k P₁ π' b').2.1 x))) ▸ b'

include H L R in
theorem nonempty : Example rec F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨π, b⟩ := R.nonempty k
  have p := forms H L σ
  obtain ⟨ρ, car, -⟩ := (p.bijection _).1 π.2 (motivic π).f
  have one := p.cuspidal _ π.2 _ ρ car
  obtain ⟨ψ, h⟩ := exists_family H L σ (A := {motivic π}) (r := π.rk) ((congrArg Multiset.sum (Multiset.map_singleton ..)).trans (Multiset.sum_singleton _))
  refine ⟨_, ψ, ρ, one.cuspidal, (one.parameters ψ).2 h, (one.exponent _).2 ?_, weights_motivic h b⟩
  show (normTwist _ (motivic π)).f.Unitary
  rw [motivic, LFunctionPoles.twist_twist, show -1 / 2 + ((-(-1 / 2) : ℝ) : ℂ) = 0 by push_cast; ring, LFunctionPoles.twist_zero]
  exact b.1

include H G T L in
theorem converse (W : St_weights) (C : ∀ (k : Fld) [NumberField k], AbelianModularity.Correspondence k) : Converse ε rec F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have tr := ((G F k σ).2.2.2.2 θ t).1 c
  have p := forms H L σ
  refine ⟨fun n ψ π cusp r x w => ?_, fun ℓ n _ ι s irr => ?_⟩
  · obtain ⟨π₀, car, -⟩ := (p.bijection n).2 π cusp
    have pos : 0 < n := cusp.1
    have one := p.cuspidal n pos π₀ π car
    have h := (one.parameters ψ).1 r
    have e : AutomorphicTensorProduct.cf π₀ pos = motivic (normTwist (1 / 2) (AutomorphicTensorProduct.cf π₀ pos)) := by
      rw [motivic, LFunctionPoles.twist_twist, show (1 : ℂ) / 2 + -1 / 2 = 0 by norm_num, LFunctionPoles.twist_zero]
    have u := (one.exponent _).1 x
    rw [show ((-(-1 / 2) : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at u
    rw [e] at h
    obtain ⟨P₀, b⟩ := (C k).motivic (normTwist (1 / 2) (AutomorphicTensorProduct.cf π₀ pos)) ⟨u, fun τ z hz =>
      ((weights_iff h).1 w _ (Multiset.mem_singleton_self _) τ _ (Multiset.mem_of_le (AbelianModularity.inf_motivic _ τ).ge (Multiset.mem_map_of_mem _ hz))).imp
        (fun q => by linear_combination q) fun q => by linear_combination q⟩
    obtain ⟨P, l⟩ := exists_pairLink σ.symm P₀
    exact ⟨P, belongs H G T L t c l.symm ((C k).everyPlace P₀ _ b) h⟩
  · have q := (C k).fontaineMazur ℓ ι c n (pull tr s) ⟨irr.1, fun V v => irr.2 V ((stable_iff (fun _ => rfl) V).1 v)⟩
    rw [show cohomology c (pull tr s).toMonoidHom = _ from cohomology_eq (θ := θ) c s.toMonoidHom,
      show dual (pull tr s).toMonoidHom = _ from (dual_comp (ρ := s.toMonoidHom) _).trans (comp_eq c)] at q
    refine .trans (.trans ⟨fun ⟨P, d, x⟩ => ?_, fun ⟨P, d, x⟩ => ?_⟩ q)
      (and_congr (geometric_iff G t c) (and_congr ((((G F k σ).2.2.2.2 θ t).2.2 ℓ n _).2.1 ι 1) (W F k σ θ t ℓ n _ _))).symm
    · obtain ⟨P', l⟩ := exists_pairLink σ P
      exact ⟨P', d, PairLink.constituent (fun _ => rfl) tr l x⟩
    · obtain ⟨P', l⟩ := exists_pairLink σ.symm P
      exact ⟨P', d, PairLink.constituent (pull_symm tr) tr.symm l x⟩

open MainClauses.AbelianCuspForms in
include H G T R in
theorem abelian_of (W : St_weights) (main : Result) : AbelianVarieties :=
  have zero (h : CorrespondenceAllNumberFields) : GaloisFormAllNumberFields := fun K _ _ ℓ _ => (exists_model K H).elim fun k ⟨_, ⟨σ⟩⟩ => galoisForm_move σ ℓ (R.galoisForm h k ℓ)
  ⟨main, zero, fun _ _ _ L F _ _ => ⟨modularity F H G T L R, nonempty F H L R,
    fun p => pairs F H G T L R fun k _ P => (R.automorphic p k P).2, fun h => ⟨pairs F H G T L R fun k _ P =>
      ((R.correspondence h k).automorphic P).exists.imp fun π b => ⟨b, fun P' => (R.correspondence h k).isogenous P P' π b⟩, converse F H G T L W (R.correspondence h)⟩⟩⟩

end MainClauses.ArithmeticGeometry.Field
