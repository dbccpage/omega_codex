import Gln.Results.AllFields.LawsOfLifts.Statement
import Gln.Results.AllFields.LawsOfLifts.CompositionFactors
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.FormalProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Filter

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.FunctorialOperations.Formal Lin
namespace Branch

variable (n n' : ℕ)

def block : GL (Fin n) ℂ × GL (Fin n') ℂ →* GL (Fin (n + n')) ℂ := MonoidHom.toHomUnits
  { toFun g := reindex finSumFinEquiv finSumFinEquiv (fromBlocks g.1.val 0 0 g.2.val)
    map_one' := by simp only [Prod.fst_one, Prod.snd_one, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
    map_mul' g h := by
      simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }

theorem algebraic {l : ℕ} {a : GL (Fin l) ℂ →* GL (Fin n) ℂ × GL (Fin n') ℂ} (h : FunctorialOperations.IsAlgebraic ((MonoidHom.fst ..).comp a)) (h' : FunctorialOperations.IsAlgebraic ((MonoidHom.snd ..).comp a)) :
    FunctorialOperations.IsAlgebraic ((block n n').comp a) := fun i j => by
  show (fun g => fromBlocks (a g).1.val 0 0 (a g).2.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ∈ _
  rcases finSumFinEquiv.symm i with p | p <;> rcases finSumFinEquiv.symm j with q | q
  exacts [h p q, SatoTateMaximalCompact.ZariskiClosure.const_mem 0, SatoTateMaximalCompact.ZariskiClosure.const_mem 0, h' p q]

end Branch
open Branch

theorem branching : Branching := fun n n' m r alg => by
  refine ⟨?_, fun c p q a b ⟨ab, br⟩ k _ A A' X X' Z rk rk' h => ?_⟩
  · obtain ⟨c, l, τ, e, h⟩ := factors (r.comp (block n n'))
    choose p q a b pa pb e' using fun j => product (h j).1
    refine ⟨c, p, q, a, b, fun j => ⟨(((h j).2.comp _).trans (pa j)).mem id fun x y => ?_, (((h j).2.comp _).trans (pb j)).mem id fun x y => ?_⟩, fun g g' G eq => ?_⟩
    · exact AlgebraicSemisimplicity.pull (algebraic n n' (a := .inl ..) SatoTateMaximalCompact.ZariskiClosure.entry_mem fun i j => SatoTateMaximalCompact.ZariskiClosure.const_mem ((1 : Matrix _ _ ℂ) i j)) _ (alg x y)
    · exact AlgebraicSemisimplicity.pull (algebraic n n' (a := .inr ..) (fun i j => SatoTateMaximalCompact.ZariskiClosure.const_mem ((1 : Matrix _ _ ℂ) i j)) SatoTateMaximalCompact.ZariskiClosure.entry_mem) _ (alg x y)
    · obtain rfl : G = block n n' (g, g') := Units.ext eq
      exact (e _).trans (Finset.prod_congr rfl fun j _ => e' j g g')
  · have L := exactLifts.2.2.2.2.2.1
    obtain ⟨G, g⟩ := exists_has rk
    obtain ⟨G', g'⟩ := exists_has rk'
    have sum : Has (A + A') fun v => block n n' (G v, G' v) := (g.and g').mono fun v x => by
      rw [show (block n n' (G v, G' v)).val.charpoly = _ from (charpoly_reindex _ _).trans (charpoly_fromBlocks_zero₁₂ ..),
        Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero, x.1, x.2]
      exact (Multiset.add_bind ..).symm
    refine (lift_iff sum st_alg L alg (((congrArg _ (Multiset.map_add ..)).trans (Multiset.sum_add ..)).trans (congrArg₂ (· + ·) rk rk')) _).2 ?_
    filter_upwards [eventually_all.2 fun j => (((lift_iff g st_alg L (ab j).1 rk _).1 (h j).1).and ((lift_iff g' st_alg L (ab j).2 rk' _).1 (h j).2.1)).and
      ((((exactOperations.2.2.2.1 k _).1 _).2 _).1.1 (h j).2.2)] with v x
    rw [br (G v) (G' v) _ rfl, Polynomial.roots_prod _ _ (Polynomial.monic_prod_of_monic _ _ fun _ _ => charpoly_monic _).ne_zero]
    refine .trans (Multiset.bind_congr fun j _ => ?_) (Multiset.bind_assoc (s := Finset.univ.val) (f := Z)).symm
    rw [System.roots_kronecker, (x j).1.1, (x j).1.2]
    exact (x j).2.symm

end SectionsAndComplements.Close.LawsOfLifts
