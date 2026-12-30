import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Main
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.WeightMonodromy
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisIsomorphismOfPairs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open _root_.MainClauses.ArithmeticGeometry.Ring

section
variable {p n : ℕ} [Fact p.Prime] {K : PadicHodge.PadicCoeffField p} {ρ ρ' : PadicHodge.Γ p → GL (Fin n) (PadicHodge.Qp p)} (h : ∀ g ∈ K.fixingSubgroup, ρ g = ρ' g)
include h

theorem D_congr {B : Type} [CommRing B] [Algebra ℤ_[p] B] (σ : PadicHodge.Γ p → B →ₐ[ℤ_[p]] B) {L : PadicHodge.PadicCoeffField p} (le : K ≤ L) : D σ L ρ = D σ L ρ' :=
  iInf_congr fun g => iInf_congr fun m => by rw [diagonalAction, diagonalAction, h g (IntermediateField.fixingSubgroup_antitone le m)]

theorem isRep_congr (r : IsRep K ρ) : IsRep K ρ' :=
  ⟨r.finite, fun a ha b hb => by rw [← h a ha, ← h b hb, ← h _ (mul_mem ha hb), r.mul a ha b hb],
    r.continuous.congr fun g m => congrArg Units.val (h g m).symm⟩

theorem isDeRham_congr (d : IsDeRham K ρ) : IsDeRham K ρ' := by rwa [IsDeRham, FontaineDdR, D_congr h _ le_rfl] at d

theorem isWeilDeligne_congr {D N} : IsFontaineWeilDeligne K ρ D N → IsFontaineWeilDeligne K ρ' D N := fun ⟨L, τ, b, s, w⟩ => by
  have e := D_congr h PadicHodge.σS s.le
  refine ⟨L, τ, b, ⟨s.le, s.finite, s.normal, ?_⟩, w.injective, ?_, w.mono_eq, fun g m => ?_⟩
  · have := s.semistable
    rwa [IsSemistable, FontaineDst, e] at this
  · rw [w.range_eq, stPart, stPart, FontaineDst, e]
  · have := w.weil_eq g m
    rwa [diagonalAction, h g m] at this
end

theorem st_above : St_above := by
  rintro F _ _ k _ σ θ c ℓ r _ ρ C cont conj all e K L ⟨hK, loc⟩
  have : Algebra.IsIntegral k CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp θ.toMonoidHom) := cont.comp (Field.Galois.Along.continuous c)
  obtain ⟨J, hJ, hθ⟩ := c
  obtain ⟨e', he⟩ : ∃ e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, ∀ x, e' x = e (J x) := ⟨e.comp J.toRingHom, fun _ => rfl⟩
  have base (a : k) : e (algebraMap F _ (σ a)) = e' a := (congrArg e (hJ a).symm).trans (he a).symm
  obtain rfl : K = completion k e' := hK.trans (congrArg _ (Set.ext fun y => σ.surjective.exists.trans
    ⟨fun ⟨a, h⟩ => ⟨a, a.2, (base a).symm.trans h⟩, fun ⟨a, m, h⟩ => ⟨⟨a, m⟩, (base _).trans h⟩⟩))
  obtain ⟨fix, -, spec, -⟩ := (wordsAgree k ℓ r _ cont).2 e'
  have same : ∀ g ∈ (completion k e').fixingSubgroup, ReciprocityAllWeights.LocalGlobalCompatibility.localRep (ρ.comp θ.toMonoidHom) e' g = L g := fun g m => by
    obtain ⟨s, hs⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (fix.le m)
    have key (x) : e' (s x) = g (e' x) := by rw [← PadicHodge.res_spec e' g, ← hs]; rfl
    exact (spec g s key).trans (loc g (θ s) (J.surjective.forall.2 fun x => by rw [hθ, ← he, ← he, key])).symm
  obtain ⟨rep, dR, ⟨D, N, wd⟩, ex, each⟩ := ((weights_of rings functors wordsAgree k ℓ r _ cont).1 C conj all).2 e'
  exact ⟨isRep_congr same rep, isDeRham_congr same dR, ⟨D, N, isWeilDeligne_congr same wd⟩, ex,
    fun D N w => each D N (isWeilDeligne_congr (fun g m => (same g m).symm) w)⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
