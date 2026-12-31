import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport
import Gln.Results.Clauses.Motives.Projectors.LefschetzTraceFormula

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Complete.Rational

open Projector (Cohomology galois pullBack)

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{0}} {f : Y ⟶ Spec (.of k)}

theorem galois_pow (i : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ∀ r : ℕ, galois f ℓ i (g ^ r) = galois f ℓ i g ^ r
  | 0 => by
    rw [pow_zero, pow_zero]
    exact (congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_id (f := f) (φ := algebraMap k CharactersWithLocalConditions.Qb))).trans ((EtaleCohomologyTheory.weilCoh ℓ).pull_id _ i)
  | r + 1 => by
    rw [pow_succ, pow_succ, ← galois_pow i g r]
    exact (congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_comp (f := f) (φ := algebraMap k CharactersWithLocalConditions.Qb) ((g ^ r : Gal(CharactersWithLocalConditions.Qb/k)) : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)
      (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) (RingHom.ext (g ^ r).commutes) (RingHom.ext g.commutes))).trans ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp _ _ i)

theorem pull_commute {Z : Scheme.{0}} {a b : Z ⟶ Z} (h : a ≫ b = b ≫ a) (i : ℕ) :
    Commute (S := Module.End ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H Z i)) ((EtaleCohomologyTheory.W ℓ).pull a i) ((EtaleCohomologyTheory.W ℓ).pull b i) :=
  ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp a b i).symm.trans ((congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) h).trans ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp b a i))

theorem commute (i : ℕ) (e : End (Over.mk f)) (g) : Commute (pullBack ℓ i e) (galois f ℓ i g) := by
  rw [pullBack, galois]
  exact pull_commute (Mixed.Tr.gal_comp_bcMap (f := f) (f' := f) e.left (Over.w e) g).symm i

def pair (h : IsProper f) (e : End (Over.mk f)) : Pair k := ⟨Y, f, e.left, Over.w e, h⟩

theorem periodic (h : IsProper f) {e : End (Over.mk f)} (he : IsPeriodic e) : IsPeriodic (pair h e).e :=
  (he.image ((Over.forget _).mapEnd (Over.mk f))).subset fun _ ⟨n, hn⟩ => ⟨_, ⟨n, rfl⟩, (map_pow ((Over.forget _).mapEnd (Over.mk f)) e n).trans hn⟩

theorem act_eq (h : IsProper f) (e : End (Over.mk f)) (i r : ℕ) (g) : ((pair h e).space ℓ i).act (g ^ r) = pullBack ℓ i e * galois f ℓ i g ^ r := by
  rw [← galois_pow]
  exact (EtaleCohomologyTheory.weilCoh ℓ).pull_comp _ _ i

theorem euler_eq (h : IsProper f) (e : End (Over.mk f)) {m n : ℕ} (zero : ∀ i, m ≤ i → Subsingleton (Cohomology f ℓ i)) (le : m ≤ n) (r : ℕ) (g) :
    ∑ i ∈ Finset.range m, (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (pullBack ℓ i e * galois f ℓ i g ^ r) = Proper.euler ((pair h e).space ℓ) n (g ^ r) := by
  refine (Finset.sum_subset (Finset.range_mono le) fun i _ hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => congrArg (_ * LinearMap.trace ℚ_[ℓ] (Cohomology f ℓ i) ·) (act_eq h e i r g).symm)
  have := zero i (not_lt.1 (mt Finset.mem_range.2 hi))
  rw [Subsingleton.elim (pullBack ℓ i e * galois f ℓ i g ^ r) 0, map_zero, mul_zero]

end MainClauses.ArithmeticGeometry.Complete.Rational
