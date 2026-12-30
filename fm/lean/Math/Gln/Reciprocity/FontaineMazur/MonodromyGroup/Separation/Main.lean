import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.SeparatedMarks
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.RationalIntegral
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.NegligibleChanges

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {p : ℕ} {y z : K → ℝ → G.Sub}

theorem Frobenius.Near.separates {V' : Frobenius P K} {N : Set K} (near : V.Near V') (h : V.Separates G p N) :
    V'.Separates G p N := fun η pos =>
  (h η pos).imp fun _ h => ⟨h.1, fun k hk => (h.2 k hk).imp fun _ h => ⟨near.isCoverFun h.1, h.2⟩⟩

theorem Frobenius.IsCover.exists_isExactCover [G.SplitPlaces] (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) :
    ∃ V' : Frobenius P K, V.Near V' ∧ V'.IsExactCover G 𝓠 := by
  obtain ⟨𝓜, moving, moves, separated⟩ := h.exists_separated
  obtain ⟨V', moves', exact⟩ := exists_frobenius (K := K) (rel := fun x y : K => x⁻¹ * y) base
    (continuous_fst.inv.mul continuous_snd) (fun g x y => by simp [mul_assoc]) (fun x y z e => by simpa [inv_mul_eq_one] using e)
    (fun f e => ⟨f 1, fun x => by simpa [inv_mul_eq_iff_eq_mul] using e 1 x⟩) moving (moves.relates moving)
  have near := moves.near moves' moving
  refine ⟨V', near, near.generates h.1, 𝓜, moving, moves', fun p hp sep => ?_⟩
  have := separated p hp (near.symm.separates sep)
  exact ⟨this, exact p hp this⟩

end FontaineMazurTheory.Monodromy
