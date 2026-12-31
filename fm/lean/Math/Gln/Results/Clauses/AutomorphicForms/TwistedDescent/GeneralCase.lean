import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL Transfer
open AutomorphicTensorProduct (CF twI cf)

theorem descent (T : Transfers) (u : St_unitary) : Descent := fun k K _ _ h g π inv => by
  have rk (χ : Hecke K) (τ : CF k) (b : IsBaseChange h {τ} (twI χ {π})) : τ.rk = π.rk := by
    simpa [AutomorphicTensorProduct.rank, twI] using (((T.2.2.1 k K h _).2 _).2 b).1.symm
  by_cases un : π.f.Unitary
  · obtain ⟨χ, τ, o, i, t, b⟩ := u k K h g π un inv
    exact ⟨χ, τ, o, i, rk χ τ b, fun _ => t, b⟩
  obtain ⟨π₀, x, u₀, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
  obtain ⟨χ, τ, o, i, -, b⟩ := u k K h g (cf π₀ π.2) u₀ fun σ s => by
    have := inv σ s
    rw [e, ArthurClozelStrongLifting.cusp_conj_twAbs] at this
    exact (ArthurClozelStrongLifting.tw_neg _ x).symm.trans ((congrArg (·.twAbs (-x : ℝ)) this).trans (ArthurClozelStrongLifting.tw_neg _ x))
  have e' : (twI χ {cf π₀ π.2}).map (normTwist x) = twI χ {π} :=
    congrArg (fun f => ({cf f π.2} : AutomorphicTensorProduct.Isob K)) ((ArthurClozelStrongLifting.tw_comm π₀ χ x).symm.trans (congrArg (·.tw χ) e.symm))
  have b' : IsBaseChange h {normTwist x τ} (twI χ {π}) := e' ▸ b.twist x
  exact ⟨χ, _, o, i, rk χ _ b', fun n => (un n).elim, b'⟩

end MainClauses.ArithmeticGeometry.Twist
