import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.AllFields.AbelianVarieties.MonodromyOperator
import Gln.Results.AllFields.AbelianVarieties.SubquotientHodgeTateWeights
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.WeilDeligneReading
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.WeilDeligneParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology AlgebraicGeometry ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (GaloisGroup IsInertiaAt)
open MainClauses.ArithmeticGeometry.Field (IsChart IsCompatible)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (GoodIff l_galois l_local)
open AutomorphicRepresentationsGL (plE)

namespace Local

theorem forall_inertia {F : Type} [Field F] [NumberField F] (v : MainClauses.AbelianCuspForms.Place F) (s : GaloisGroup F) (p : Prop) :
    (IsInertiaAt v s → p) ↔ ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → s ∈ 𝔓.inertia (GaloisGroup F) → p :=
  ⟨fun h 𝔓 max lies m => h ⟨𝔓, max.isPrime, lies, m⟩, fun h ⟨𝔓, _, lies, m⟩ =>
    have := v.isMaximal
    h 𝔓 (Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal) lies m⟩

theorem monodromy_flat {x : LocalCorrespondence.LF} {r : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (W : LocalCorrespondence.WD x r) {y : WeilDeligneTheory.Pt} (h : M.pt = y) (U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ r) (e : U.Iso (h ▸ M.fl W)) : W.N = 0 ↔ U.N = 0 := by
  subst h
  obtain ⟨X, e, -⟩ := e
  replace e : X.val * U.N = W.N * X.val := e
  rw [← X.mul_right_eq_zero (a := U.N), e, X.mul_left_eq_zero]

variable {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k] {σ : k ≃+* F} {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {w : ℤ} {ψ : AutomorphicRepresentation.Fam F r}
  {D : Field.Factors F} {R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {A : AutomorphicTensorProduct.Isob k} (h : IsCompatible w ψ D ι σ R A) (v : MainClauses.AbelianCuspForms.Place F)
include h

theorem good {c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k} (g : MainClauses.ArithmeticGeometry.IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) : GoodIff R (plE σ v) (ψ.fin v).Unr := by
  obtain ⟨⟨V, hV⟩, par⟩ := h.compatible.finite (plE σ v)
  obtain ⟨a, b, -⟩ := l_galois k ℓ ι c r R _ V g hV
  have p : (ψ.fin v).Unr ↔ SymmetricPowerDeduction.Loc.Unr (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k (plE σ v)) A) := (TransferCuspidality.R.LocalFrobeniusEigenvalues.core σ v _ _ (h.has.1 v)).1
  rw [← par V hV] at p
  replace p := p.trans (l_local.unramified (WeilDeligneTheory.ptV k _) r _).symm
  exact ⟨fun x 𝔓 y z => p.trans (a x 𝔓 y z).1, fun e x => p.trans (b e x).1⟩

theorem monodromy (away : (ℓ : 𝓞 k) ∉ (plE σ v).asIdeal) : (ψ.fin v).N = 0 ↔ ∀ᶠ g : Gal(CharactersWithLocalConditions.Qb/k) in 𝓝 1,
    ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver (plE σ v).asIdeal → g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k) → R g = 1 := by
  obtain ⟨V, hV⟩ := (h.compatible.finite (plE σ v)).1
  obtain ⟨M, e, ext⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  obtain ⟨⟨U, fss⟩, iso⟩ := h.weilDeligne v V M e ext hV
  refine (monodromy_flat M _ e U (iso U fss)).trans (.trans ?_ (monodromy_iff (hV.resolve_right fun a => away a.1).2))
  rw [fss.1]
  exact AutomorphicRepresentationsGL.Wf.mapN1 (x := WeilDeligneTheory.ptV k _) _ V

end Local

theorem st_local : St_local := fun a ε rec L F _ _ ℓ r m _ ι w ψ D ρ side v => by
  have good (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) (θ) (t : IsChart σ θ) : GoodIff (ρ.comp θ.toMonoidHom) (plE σ v) (ψ.fin v).Unr := by
    obtain ⟨c⟩ := Etale.nonempty_equiv k
    obtain ⟨A, h⟩ := side.models k σ θ t
    exact Local.good h v ((Field.geometric_iff Field.st_galois t c).1 side.geometric.1)
  refine ⟨fun away => ?_, good⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨A, h⟩ := side.models k σ θ t
  have along : Field.Galois.Along σ θ := t
  have : Algebra.IsIntegral k CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  replace away := mt (Field.Galois.natCast_mem_plE σ v ℓ).1 away
  have move (g : Gal(CharactersWithLocalConditions.Qb/k)) : (IsInertiaAt v (θ g) → ρ (θ g) = 1) ↔
      ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver (plE σ v).asIdeal → g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k) → ρ.comp θ.toMonoidHom g = 1 :=
    (Local.forall_inertia v _ _).trans (along.forall_primes v fun _ _ p => imp_congr (p.inertia g) Iff.rfl)
  refine ⟨⟨fun u => θ.surjective.forall.2 fun g => (move g).2 fun 𝔓 max lies => (((good k σ θ t).1 away 𝔓 max lies).1 u) g, fun u => ?_⟩,
    (Local.monodromy h v away).trans ⟨fun u => ?_, fun u => ?_⟩⟩
  · have max := (WeilDeligneTheory.ptV k (plE σ v)).max
    have lies : (WeilDeligneTheory.ptV k (plE σ v)).P.LiesOver (plE σ v).asIdeal := ⟨(WeilDeligneTheory.ptV k (plE σ v)).ov.symm⟩
    exact ((good k σ θ t).1 away _ max lies).2 fun g => (move g).1 (u _) _ max lies
  · refine ((along.symm.continuous.tendsto' 1 1 (map_one _)).eventually u).mono fun s p => ?_
    have := (move _).2 p
    rwa [θ.apply_symm_apply] at this
  · exact ((along.continuous.tendsto' 1 1 (map_one _)).eventually u).mono fun g p => (move g).1 p

theorem st_weights : St_weights := fun F _ _ X f d ℓ r n _ H ρ var coh _ ⟨S, p, top, sub⟩ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨var', -, -, coh', -⟩ := Field.st_geometry Field.st_galois F k σ X f d
  obtain ⟨⟨N, j, closed, eq⟩, all⟩ := hodgeTate.2 k X _ d (var' var)
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  refine (Field.hasWeights_iff t ρ fun h => ∀ a ∈ h, a = 0 ∨ a = 1).2 fun e h w a mem => ?_
  have has := ((((all N j closed eq 1).2 ℓ).2.2.2 r _ ((coh' θ t ℓ r 1 H).1 coh)).weights e (ι.toRingHom.comp (e.comp (algebraMap k CharactersWithLocalConditions.Qb))) _).2 rfl
  have := Local.weights_subset (T := ρ.comp θ.toMonoidHom) (R := H.comp θ.toMonoidHom) ⟨S, p, top, fun g => sub (θ g)⟩ has w a mem
  rw [Hodge.hodgeTypes, Finset.sum_range_succ, Finset.sum_range_one, Multiset.mem_add] at this
  exact this.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate

end MainClauses.ArithmeticGeometry.AbelGeometry
