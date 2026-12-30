import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry

def PureWeilDeligne : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsPure σ R w →
    ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V →
      ∀ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w

theorem DualFunctionalEquation.monodromy (main : PureRepresentations) (geo : PureGeometricRepresentations.St_geo) (twist : PureGeometricRepresentations.St_twist) (wm : ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy)
    (step : PureGeometricRepresentations.St_monodromy) : PureWeilDeligne := fun F _ c ℓ _ σ r R w g p v => by
  obtain ⟨A, -, -, ex, -⟩ := (main F c ℓ σ r R w g p).form
  refine ⟨(ex.finite v).1, fun V hV Φ deg => ?_⟩
  obtain rfl | pos := r.eq_zero_or_pos
  · exact ⟨Subsingleton.elim _ _, fun i => ⟨fun x _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _) |> bot_le (α := Submodule _ _), fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun x _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨m, u, V', sum, ⟨N, tw⟩, pure⟩ := (step geo twist wm F c ℓ σ r R w pos g p v).2 V hV
  have size : GaloisComparison.qq (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
  have := pure Φ deg
  rw [N, tw, sum, show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, size, zpow_neg_one, inv_inv, zpow_natCast] at this
  exact ReciprocityAllWeights.WeightMonodromy₂.IsPure.of_smul (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot) this

end MainClauses.ArithmeticGeometry
