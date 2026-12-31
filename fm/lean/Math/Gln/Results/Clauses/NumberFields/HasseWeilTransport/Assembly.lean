import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Steps
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicReciprocity
import Gln.Results.Clauses.LFunctions.Growth.Families
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Algebraic Matching Has)

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {ℓ r : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {ψ : Fam F r} {A : AutomorphicTensorProduct.Isob k} {w : ℤ} {D : Factors F} {m : ℕ}

theorem poles_eq {R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : IsExact ι R A fun _ => w) {D : LocalFactors k} (f : MainClauses.ArithmeticGeometry.IsSerreFactors ι R D w) {T C η Λ}
    (c : MainClauses.ArithmeticGeometry.IsCompleted D w T C η Λ) : T = poles (Factor.twist A w) := by
  obtain ⟨⟨μ, -, c⟩, z, -⟩ := c
  rw [show (fun v z => D.linv v (z + w / 2)) = LocalLanglandsTheory.localLFactorInv (Factor.twist A w) from funext₂ fun v s => by
    rw [(Etale.finite_eq h f).1, Factor.linv_twist_eq_shift LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal]] at c
  refine (poles_main.2.1 k _ (Factor.unit h)).2.1 _ _ _ _ _ c fun s e one => ?_
  have := z _ e
  rw [← Factor.half, Complex.add_re, Complex.ofReal_re] at this
  linarith

theorem order_eq {R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : IsExact ι R A fun _ => w) {D : LocalFactors k} (f : MainClauses.ArithmeticGeometry.IsSerreFactors ι R D w) {m' : ℕ}
    (c : ∃ C η Λ, MainClauses.ArithmeticGeometry.IsCompleted D w (Multiset.replicate m 0) C η Λ) (c' : ∃ C η Λ, MainClauses.ArithmeticGeometry.IsCompleted D w (Multiset.replicate m' 0) C η Λ) : m = m' := by
  obtain ⟨_, _, _, c⟩ := c
  obtain ⟨_, _, _, c'⟩ := c'
  exact Multiset.replicate_left_injective _ ((poles_eq h f c).trans (poles_eq h f c').symm)

structure HasseWeilTransportHypotheses : Prop where
  adic : ModelsAdic
  growth : Growth.Result
  selberg : Growth.SelbergClass

variable (F) in
theorem exists_model (H : HasseWeilTransportHypotheses) : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F) := H.adic.1.2.2.2.1.1.1 F

variable (H : HasseWeilTransportHypotheses) (G : St_galois) (T : St_factors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)

omit [NumberField F] [NumberField k] in
theorem comp_eq (c : Qb ≃ₐ[k] AlgebraicClosure k) : ρ.comp (c.autCongr.symm.trans θ).toMonoidHom = (ρ.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom :=
  MonoidHom.ext fun _ => rfl

omit [NumberField F] [NumberField k] in
theorem dual_comp {Γ : Type} [Group Γ] (e : Γ →* Gal(AlgebraicClosure F/F)) : dual (ρ.comp e) = (dual ρ).comp e := MonoidHom.ext fun _ => rfl

include G in
theorem geometric_iff (t : IsChart σ θ) (c : Qb ≃ₐ[k] AlgebraicClosure k) : Geometric ρ ↔ IsGeometric ((ρ.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom) :=
  (Model.geometric_iff (((G F k σ).2.2.2.2 θ t).1 c)).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

include G in
theorem matching_iff (t : IsChart σ θ) (c : Qb ≃ₐ[k] AlgebraicClosure k) (h : Has σ ψ A) :
    Matching ι ρ ψ ↔ Matches ι ((ρ.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom) A := by
  rw [← comp_eq]
  exact Model.matching_iff (((G F k σ).2.2.2.2 θ t).1 c) h

include H L in
theorem forms (σ : k ≃+* F) : Model.Forms rec σ := ((H.adic.1.2.2.2.2 a ε rec L).1 k F σ).1

include H L in
theorem finite (h : Has σ ψ A) (x : CompletedLFunctionResults.Aux F) (v) : CompletedLFunctionResults.InverseLocalLFactor₂ x ψ (.inl v) = LocalLanglandsTheory.localLFactorInv A (plE σ v) ∧ (x.c = 1 → CompletedLFunctionResults.epsAt ε x ψ (.inl v) = LocalLanglandsTheory.localEpsilonFactor A (plE σ v)) :=
  (((H.adic.1.2.2.2.2 a ε rec L).1 k F σ).2.2 r ψ A h).1.finite x v

include H G T L in
theorem core (t : IsChart σ θ) (c : Qb ≃ₐ[k] AlgebraicClosure k) (h : Has σ ψ A) (g : IsGeometric ((ρ.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom))
    (ex : IsExact ι (ρ.comp θ.toMonoidHom) A fun _ => w) (fac : MainClauses.ArithmeticGeometry.IsSerreFactors ι (ρ.comp θ.toMonoidHom) (D.along σ) w)
    (done : ∃ C η Λ, MainClauses.ArithmeticGeometry.IsCompleted (D.along σ) w (Multiset.replicate m 0) C η Λ) : IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ := by
  have W := ((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ
  have p₀ := DualFunctionalEquation.isPure_of_exact c LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g ex fun _ _ => rfl
  have p := (W.2.1 ι w).2 p₀
  have geo := (geometric_iff G t c).2 g
  obtain ⟨⟨A', alg, sat, -, one⟩, one', -⟩ := pureMotives.2.2.2.1 k c ℓ ι r _ w g p₀
  obtain rfl := one A (.inr ⟨_, ex⟩)
  have int := ((W.2.2.2.2 ι D w).1 fac).1
  have iso : Isobaric rec ψ .univ := ((forms H L σ).isobaric r ψ).2.1.2 ⟨A, h⟩
  have mt := (matching_iff G t c h).2 sat
  obtain ⟨e, e'⟩ := Etale.finite_eq ex fac
  have aut (x : CompletedLFunctionResults.Aux F) (v) : D.linv v = CompletedLFunctionResults.InverseLocalLFactor₂ x ψ (.inl v) ∧ (x.c = 1 → D.eps v = CompletedLFunctionResults.epsAt ε x ψ (.inl v)) :=
    ⟨((finite H L h x v).1.trans ((congrFun e _).symm.trans (congrArg D.linv ((plE σ).symm_apply_apply v)))).symm,
      fun y => (((finite H L h x v).2 y).trans ((congrFun e' _).symm.trans (congrArg D.eps ((plE σ).symm_apply_apply v)))).symm⟩
  have all (k : Fld) [NumberField k] (σ : k ≃+* F) (θ) (t : IsChart σ θ) : ∃ A, IsCompatible w ψ D ι σ (ρ.comp θ.toMonoidHom) A := by
    have W := ((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ
    obtain ⟨c⟩ := Etale.nonempty_equiv k
    obtain ⟨A, h⟩ := ((forms H L σ).isobaric r ψ).2.1.1 iso
    have g := (geometric_iff G t c).1 geo
    have p := (W.2.1 ι w).1 p
    obtain ⟨⟨A', -, -, ex, one⟩, -⟩ := pureMotives.2.2.2.1 k c ℓ ι r _ w g p
    obtain rfl := one A (.inl ((matching_iff G t c h).1 mt))
    obtain ⟨x, y⟩ := (H.adic.1.2.2.1 F).1 1
    have fac := (W.2.2.2.2 ι D w).2 ⟨int, fun v => ⟨(ex.finite _).1, fun V hV => ⟨(aut x v).1.trans ((finite H L h x v).1.trans (Factor.finite_eq ex _ V hV).1),
      ((aut x v).2 y).trans (((finite H L h x v).2 y).trans (Factor.finite_eq ex _ V hV).2)⟩⟩⟩
    have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
    refine ⟨A, h, ex, fac, fun v V M e o hV => ⟨(par.fss (WeilDeligneTheory.ptV k _) _ _).1, fun V' fss => ?_⟩, fun v => (pureWeilDeligne k c ℓ ι r _ w g p v).2,
      fun S C η Λ d => artinConductor k ℓ ι r _ _ w S C η Λ fac (((((T F k σ).2 D w).1 int.symm).2.2 S C η Λ).2 d)⟩
    obtain ⟨s, q⟩ := (par.fss (WeilDeligneTheory.ptV k _) _ _).2 _ fss
    exact Model.iso_flat M _ e _ s ((h.1 v M e o).trans (q.trans ((ex.finite _).2 V hV)).symm)
  obtain ⟨m', tate, -, done'⟩ := serrePolesOfExact k ℓ ι r _ _ A w ex g.continuous alg sat
  obtain rfl := order_eq ex fac done (done' _ fac)
  rw [← comp_eq] at tate
  refine ⟨⟨⟨(((forms H L σ).isobaric r ψ).1 _).2.2 ⟨A, h, fun π mem => ⟨_, rfl, ?_⟩⟩, (Model.algebraic_iff transfers_holds.2.1 h).2 alg⟩, aut,
      done.imp fun C => Exists.imp fun η => Exists.imp fun Λ => ((((T F k σ).2 D w).1 int.symm).2.2 _ C η Λ).1,
      ((T F k σ).2 D w).2 m r (Growth.ofFactors (H.growth.2.2.2.2 k).standard ex e done) (Growth.ofFactors (H.selberg.2.1 k).standard ex e done)⟩,
    ⟨geo, p⟩, fun ψ' i => (H.adic.2 a ε rec L F ℓ r ι).form_unique ρ ψ ψ' iso i mt, ?_,
    fun D' => ⟨fun s => (T F k σ).1.1 (one'.unique ((W.2.2.2.2 ι D' w).2 ⟨s.1, s.2 k σ θ t⟩) fac), ?_⟩,
    (((G F k σ).2.2.1 _ (((G F k σ).2.2.2.2 θ t).1 c) ℓ r ρ).1 w m).2 tate, all⟩
  · rw [neg_div, neg_neg, Factor.half]
    exact Factor.unit ex _ (Multiset.mem_map_of_mem _ mem)
  · exact ((Model.semisimple_iff c.autCongr.symm _).2.trans (Model.semisimple_iff θ ρ).2).symm.trans
      ((Etale.card_eq_one_iff Collection.Top.reciprocity.1 c g alg sat).symm.trans ((forms H L σ).unique r ψ A h).2.2.2)
  · rintro rfl
    exact ⟨int, fun k _ σ θ t => (all k σ θ t).elim fun _ b => (((((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).2.2.2.2 ι D' w).1 b.factors).2⟩

include H L in
theorem exists_family (σ : k ≃+* F) (e : AutomorphicTensorProduct.rank A = r) : ∃ ψ : Fam F r, Has σ ψ A := e ▸ (forms H L σ).exist A

variable (F)

include H G T L in
theorem pure : PureRepresentations ε rec F := fun ℓ r _ ι ρ w geo p => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have W := ((G F k σ).2.2.2.2 θ t).2.2 ℓ r
  have g := (geometric_iff G t c).1 geo
  have p := ((W ρ).2.1 ι w).1 p
  obtain ⟨⟨A, alg, sat, ex, -⟩, -⟩ := pureMotives.2.2.2.1 k c ℓ ι r _ w g p
  obtain ⟨m, -, ⟨D, fac, -⟩, done⟩ := serrePolesOfExact k ℓ ι r _ _ A w ex g.continuous alg sat
  obtain ⟨D, rfl⟩ := (T F k σ).1.2 D
  obtain ⟨ψ, h⟩ := exists_family H L σ ex.rank
  obtain ⟨x, y, -⟩ := functionalEquation.2.2.2.2.1 k c ℓ ι r _ w g p
  rw [dual_comp] at x y
  exact ⟨⟨ψ, D, m, core H G T L t c h g ex fac (done _ fac)⟩, (geometric_iff G t c).2 x, ((W _).2.1 ι _).2 y⟩

include H G L in
theorem geometric : GeometricRepresentations rec F := fun ℓ r _ ι ρ geo => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have g := (geometric_iff G t c).1 geo
  obtain ⟨A, alg, sat, -⟩ := pureMotives.2.2.2.2.2 k ℓ ι r _ g
  obtain ⟨ψ, h⟩ := exists_family H L σ (IsobaricReciprocityDirectSums.rank_eq sat)
  have iso : Isobaric rec ψ .univ := ((forms H L σ).isobaric r ψ).2.1.2 ⟨A, h⟩
  exact ⟨⟨ψ, iso, (Model.algebraic_iff transfers_holds.2.1 h).2 alg, fun ψ' i => (H.adic.2 a ε rec L F ℓ r ι).form_unique ρ ψ ψ' iso i ((matching_iff G t c h).2 sat)⟩,
    fun irr => (DualFunctionalEquation.exists_weight c isobaricReciprocity LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g ((Model.semisimple_iff θ ρ).2.2 irr)).imp fun w => ((((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).2.1 ι w).2⟩

end MainClauses.ArithmeticGeometry.Field
