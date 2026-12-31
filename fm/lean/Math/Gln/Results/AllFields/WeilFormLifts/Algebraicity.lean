import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.Clauses.GaloisRepresentations.LGroup.HolomorphicAlgebraic
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CharactersToWeilDeligne
import Gln.Results.Clauses.AutomorphicForms.Functoriality.BlockDiagonalEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open FunctorialOperations.Trick (G)
open LGroupGaloisRepresentations.LGroupRepresentations (regProd)

theorem reg_comp {ι : Type} {τ : ι → Type} {n : ι → ℕ} {m l : ℕ} {R : G τ n →* GL (Fin m) ℂ} {r' : GL (Fin m) ℂ →* GL (Fin l) ℂ}
    (alg : ∀ p q, (fun a => (R a).val p q) ∈ regProd τ n) (alg' : FunctorialOperations.IsAlgebraic r') (b c) : (fun a => (r' (R a)).val b c) ∈ regProd τ n := by
  let P : (GL (Fin m) ℂ → ℂ) →ₐ[ℂ] G τ n → ℂ := AlgHom.pi fun a => Pi.evalAlgHom ℂ _ (R a)
  let I : (G τ n → ℂ) →ₐ[ℂ] G τ n → ℂ := AlgHom.pi fun a => Pi.evalAlgHom ℂ _ a⁻¹
  refine (Subalgebra.mem_comap _ P _).1 (Algebra.adjoin_le ?_ (alg' b c))
  rintro φ (⟨p, q, rfl⟩ | ⟨p, q, rfl⟩)
  · exact alg p q
  · refine (Subalgebra.mem_comap _ P _).2 ?_
    rw [show P (fun g => g⁻¹.val p q) = I fun a => (R a).val p q from funext fun a => congrArg (fun z : GL (Fin m) ℂ => z.val p q) (map_inv R a).symm]
    refine (Subalgebra.mem_comap _ I _).1 (Algebra.adjoin_le ?_ (alg p q))
    rintro ψ ⟨i, t, u, w, rfl | rfl⟩
    · exact Algebra.subset_adjoin ⟨i, t, u, w, .inr rfl⟩
    · exact Algebra.subset_adjoin ⟨i, t, u, w, .inl rfl⟩

theorem s_alg : St_alg := fun _ _ _ _ 𝒲 _ F _ _ J _ E _ _ _ n m r ⟨c, h, ss⟩ => by
  have alg := LGroupGaloisRepresentations.LGroupRepresentations.alg (τ := fun i => Emb F (E i)) ((Units.coeHom _).comp (r.comp SemidirectProduct.inl))
    (Units.continuous_val.comp (c.comp (continuous_id.prodMk continuous_const))) h
  refine ⟨alg, fun l r' a => ⟨?_, fun p q => (LGroupGaloisRepresentations.LGroupRepresentations.hol (reg_comp (R := r.comp SemidirectProduct.inl) alg a p q)).2, ?_⟩⟩
  · exact (FunctorialOperations.Std.continuous_of_val (continuous_matrix fun p q => SatoTateMaximalCompact.ZariskiClosure.continuous _ (a p q))).comp c
  · exact (FunctorialOperations.Local.semisimple_iff _).2 (FunctorialOperations.st_alg.semisimple _ m l r' r a ((FunctorialOperations.Local.semisimple_iff _).1 ss))

end SectionsAndComplements.Close.Gr
