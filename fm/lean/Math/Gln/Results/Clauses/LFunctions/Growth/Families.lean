import Gln.Results.Clauses.LFunctions.Growth.Statement
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Main
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesConductorMain
import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.EllipticCurves.Modularity.Main
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main
import Gln.Results.Clauses.Motives.Projectors.EquivariantImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain AlgebraicGeometry Filter Complex Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {Q : Property} {k : Fld} [NumberField k] (H : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → Q k (localLFactorInv A) (poles A) (AutomorphicTensorProduct.rank A))
include H

theorem of_completes {A : Isob k} (u : AutomorphicTensorProduct.Unit A) {L μ T C η Λ n} (e : L = localLFactorInv A) (c : Completes L μ T C η Λ) (z : ∀ s, Λ s = 0 → s.re = 1 / 2)
    (r : AutomorphicTensorProduct.rank A = n) : Q k L T n := by
  subst e r
  obtain rfl := (poles_main.2.1 k A u).2.1 _ _ _ _ _ c fun s e => by rw [z s e]; norm_num
  exact H A u

variable {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {w : ℤ}

theorem ofFactors {A : Isob k} (h : IsExact σ R A fun _ => w) {D m} (e : D.linv = localLFactorInv A) (c : ∃ C η Λ, IsCompleted D w (Multiset.replicate m 0) C η Λ) :
    OfFactors Q D w m r := by
  obtain ⟨C, η, Λ, ⟨μ, -, c⟩, z, -⟩ := c
  refine of_completes H (Factor.unit h) (funext₂ fun v s => ?_) c (fun s e => ?_) (.trans ?_ h.rank)
  · rw [e, Factor.linv_twist_eq_shift compatibilityPrerequisites_holds.supercuspidalCorrespondence₅]
  · have := z _ e
    rw [← Factor.half, add_re, ofReal_re] at this
    linarith
  · exact congrArg Multiset.sum (Multiset.map_map ..)

theorem ofGalois {c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k} (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) (a : IsAutomorphic c σ R w) : OfGalois Q c σ R w := by
  obtain ⟨A, alg, sat, ex, -⟩ := a.form
  obtain ⟨m, t, p⟩ := serrePolesOfExact k ℓ σ r R _ A w ex g.continuous alg sat
  exact ⟨m, t, p, fun D d => ofFactors H ex (serreFactorsAreAutomorphic k ℓ σ r R A w ex D d).1 (p.2 D d)⟩

theorem families : Families Q k where
  standard := H
  rankinSelberg A B u u' := by
    obtain ⟨Y, uY, rk, hF, -, -, n, -⟩ := grand_riemann_hypothesis_holds.2.2.2.2.2.1 k A B u u'
    rw [show (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) = localLFactorInv Y from funext fun v => by rw [← (hF v).1]; rfl, ← rk]
    exact ⟨_, n, H Y uY⟩
  artin n r h := by
    obtain ⟨⟨A, cA, -⟩, all⟩ := (artin_correspondence_holds.2.2.2.1 k).2 n r h
    obtain ⟨⟨p, m, a, η, Λ, -, -, -, c⟩, -⟩ := artin_correspondence_holds.2.2.2.2.2.1 k n r h
    obtain ⟨c, z, -⟩ := c _ rfl
    exact of_completes H cA.unitary (funext fun v => ((all A cA).2.2.2.2.2 v).1.symm) c z (all A cA).2.1
  elliptic W _ := by
    obtain ⟨A, U, D, f, L, ⟨c⟩, side⟩ := Elliptic.result.1 k W
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨ι⟩, ⟨ρ, hρ⟩, G⟩ := side 2
    obtain ⟨⟨R, hR⟩, real⟩ := (G c ι ρ hρ).semisimplification
    exact ⟨A, U, D, f, L, ofFactors H (real R hR).2.1.compatible L.automorphic.1 L.system.completed⟩
  variety X f d hf := by
    obtain ⟨b, P, h, all⟩ := Variety.result.2.2.2.1 k X f d hf
    refine ⟨b, P, h, fun i => ?_⟩
    obtain ⟨A, U, D, m, L⟩ := all i
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ρ, coh⟩ := h.cohomology 2 i
    obtain ⟨c⟩ := L.2.1
    obtain ⟨⟨ι⟩, G⟩ := L.2.2 2
    exact ⟨A, U, D, m, L, ofFactors H (G c ι ρ coh).realises.compatible L.1.automorphic.1 L.1.system.completed⟩
  pure c ℓ _ σ r R w g p := ofGalois H g (pureMotives.2.2.2.1 k c ℓ σ r R w g p)
  subquotient c X f d ℓ _ σ i m r n R R' T hf coh tw sub :=
    have h := (((pureMotives.2.2.2.2.1 k c X f d hf ℓ σ i).2 r R coh).2.2 m).2 R' tw n T sub
    ofGalois H h.1 h.2
  projector c X f d ℓ _ σ i m u n T hf real := by
    obtain ⟨-, T₀, ⟨ι, inj, -, equiv⟩, tw⟩ := real
    obtain ⟨⟨r, R, coh⟩, all⟩ := pureMotives.2.2.2.2.1 k c X f d hf ℓ σ i
    obtain ⟨⟨R', tw'⟩, all⟩ := (all r R coh).2.2 m
    obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℚ_[ℓ] (Projector.Cohomology f ℓ i), ∀ g,
      (R g).val = (LinearMap.toMatrix b b (Projector.galois f ℓ i g)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := coh
    obtain ⟨W, p, top, sub⟩ : IsSubquotient T₀ R := Projector.Image.isSubquotient (B := Algebra.TensorProduct.basis (PadicAlgCl ℓ) b)
      (fun g => (hb g).trans (LinearMap.toMatrix_baseChange _ _ b b).symm) inj equiv
    have h := all R' tw' n T ⟨W, p, top, fun g v mem => by
      rw [tw g, tw' g, smul_mulVec, smul_mulVec, map_smul, (sub g v mem).2]
      exact ⟨W.smul_mem _ (sub g v mem).1, rfl⟩⟩
    exact ofGalois H h.1 h.2

end MainClauses.ArithmeticGeometry.Growth
