import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.RiemannFormDeterminant
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.InfinitesimalPoints
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.QuotientIsogenyRank

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms

namespace PolarisationKernelCard

theorem schemeRank_eq_card (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (G : Scheme.{0})
    (κ : G ⟶ A.X.left) (hκ : IsSubgroupScheme A κ) (hfin : IsFinite (κ ≫ A.X.hom)) (h : (schemeRank A κ : k) ≠ 0) :
    schemeRank A κ = Nat.card {x : A.Pt // ∃ t, t ≫ κ = x.left} := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨-, e, he⟩ := rank_points infinitesimal rank_dvd MainClauses.AbelianCuspForms.dimension k p A G κ hκ hfin
    rcases e with _ | e
    · rw [he, pow_zero, Nat.mul_one]
    · exact absurd (by rw [he]; simp) h
  · have := CharP.charP_to_charZero k
    exact Rosati.schemeRank_eq_card k A G κ hκ hfin

end PolarisationKernelCard

theorem kernelCard : LKernelCard := by
  intro k _ _ B 𝓛 hA h
  obtain ⟨-, G, κ, hκ, hfin, hrank, hK⟩ := theta_kernel k B 𝓛 hA
  have he := PolarisationKernelCard.schemeRank_eq_card k B G κ hκ hfin (by rw [hrank, Nat.cast_pow]; exact pow_ne_zero _ h)
  exact ⟨Subgroup.ofDiv {x : B.Pt | ∃ t, t ≫ κ = x.left} ⟨1, (hκ.2 _).1⟩ fun x hx y hy => (hκ.2 _).2 x y hx hy,
    he.symm.trans hrank, hK⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
