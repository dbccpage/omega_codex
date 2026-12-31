import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.FiniteDualNumbers
open FramedDeformation.DerivationSelmerStatements
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev DualNumberRing (Λ : CompleteNoetherianLocalAlgebra E) : Type := TrivSqZeroExt Λ.R Λ.R

theorem mem_jac {Λ : CompleteNoetherianLocalAlgebra E} (x : DualNumberRing Λ) (hx : x.fst ∈ maximalIdeal Λ.R) :
    x ∈ Ideal.jacobson (⊥ : Ideal (DualNumberRing Λ)) := by
  rw [Ideal.mem_jacobson_bot]
  intro y
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have h1 : -(x.fst * y.fst) ∈ maximalIdeal Λ.R := neg_mem (Ideal.mul_mem_right _ _ hx)
  have h2 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h1
  convert h2 using 1
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one]
  ring

theorem fin_dn (Λ : CompleteNoetherianLocalAlgebra E) [Finite Λ.R] : Finite (DualNumberRing Λ) := inferInstanceAs (Finite (Λ.R × Λ.R))

theorem nil_jac (Λ : CompleteNoetherianLocalAlgebra E) [Finite Λ.R] : ∃ N, Ideal.jacobson (⊥ : Ideal (DualNumberRing Λ)) ^ N = ⊥ := by
  haveI := fin_dn Λ
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := DualNumberRing Λ)
  exact ⟨N, hN⟩

theorem fst_alg (Λ : CompleteNoetherianLocalAlgebra E) (o : OE E) : (algebraMap (OE E) (DualNumberRing Λ) o).fst = algebraMap (OE E) Λ.R o := rfl

def dc (Λ : CompleteNoetherianLocalAlgebra E) [Finite Λ.R] : CompleteNoetherianLocalAlgebra E :=
  haveI := fin_dn Λ
  haveI : IsNoetherianRing (DualNumberRing Λ) := isNoetherian_of_finite _ _
  artinianCompleteLocal (B := DualNumberRing Λ) (nil_jac Λ).choose_spec
    (fun o h => mem_jac _ (by rw [fst_alg]; exact Λ.lam o h))
    (fun r => ⟨(Λ.res r.fst).choose, mem_jac _ (by
      rw [TrivSqZeroExt.fst_sub, fst_alg]; exact (Λ.res r.fst).choose_spec)⟩)

theorem existsDualNumberCNL_holds : ExistsDualNumberCNL := by
  intro l _ E Λ _ hfin
  have := hfin
  refine ⟨dc Λ, TrivSqZeroExt.inlAlgHom (OE E) Λ.R Λ.R, TrivSqZeroExt.fstHom (OE E) Λ.R Λ.R,
    TrivSqZeroExt.inr (1 : Λ.R), ⟨fun c => rfl, rfl, ?_, fun c hc => ?_, fun a => ⟨a.fst, a.snd, ?_⟩⟩⟩
  · exact TrivSqZeroExt.inr_mul_inr _ _ _
  · have h0 : (TrivSqZeroExt.inl c * TrivSqZeroExt.inr (1 : Λ.R) : DualNumberRing Λ) = 0 := hc
    have := congrArg TrivSqZeroExt.snd h0
    simpa using this
  · have e : ∀ b : DualNumberRing Λ, b = TrivSqZeroExt.inl b.fst + TrivSqZeroExt.inl b.snd * TrivSqZeroExt.inr 1 :=
      fun b => by ext <;> simp
    exact e a

end FramedDeformation.FiniteDualNumbers
end
