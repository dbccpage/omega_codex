import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Conductor
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Artin.TotallyRealFields
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Artin.FunctionalEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters

open NumberField Filter Topology Matrix FontaineMazurTheory.Local.Parameters
open scoped Kronecker

namespace FontaineMazurTheory.Automorphy.Parameters

variable [Correspondence]

theorem Artin.IsEven.exists_mem {n : ℕ} {B : CharactersWithLocalConditions.G →* Matrix (Fin n) (Fin n) ℂ} (even : Artin.IsEven B) :
    ∃ Q ∈ cuspidal, ∀ {p j g}, HasDegree j g → Q.trace p j g = (B g.val).trace := by
  have one {w c} (h : WeilDeligneTheory.IsConjAt rationals w c) : B c = 1 := h.elim fun σ h => even.conj σ c (RingHom.ext fun z => (h.2 z).symm)
  have irr : WeilDeligneTheory.Irred (B.comp (CharactersWithLocalConditions.Gal rationals).subtype) := by
    refine ⟨even.pos, fun V stable => or_iff_not_imp_left.2 fun ne => Submodule.eq_top_iff'.2 fun y => ?_⟩
    obtain ⟨x, mem, x0⟩ := V.ne_bot_iff.1 ne
    obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 x0
    have all : ⊤ ≤ V.comap ((mulVecBilin ℂ ℂ).flip x) :=
      even.span ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun g => stable ⟨g, mem_gal g⟩ x mem)
    simpa [vecMulVec_mulVec, hi] using all (Submodule.mem_top (x := vecMulVec y (Pi.single i (x i)⁻¹)))
  obtain ⟨π, -, fin, re⟩ := Correspondence.transfers.c5 rationals n (B.comp (CharactersWithLocalConditions.Gal rationals).subtype)
    ((Artin.isLocallyConstant_of_smooth even.smooth).continuous.comp continuous_subtype_val) irr
    fun _ _ h => ⟨1, (one h).trans (one_smul ..).symm⟩
  obtain ⟨Q, h⟩ := exists_writes (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π)
  refine ⟨Q, ⟨π, Correspondence.transfers.c3c rationals π (.inr ⟨realPlace, fun a mem => ?_⟩), h⟩, fun {p j g} deg => ?_⟩
  · obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.exists_conjAt rationals realPlace.1
    rw [(re realPlace ⟨c, mem_gal c⟩ hc).1 (one hc)] at mem
    simp [Multiset.eq_of_mem_replicate mem]
  · obtain ⟨V, -, rep, par⟩ := fin (placeAt p)
    rw [h.trace_eq deg, par]
    exact (congrFun (LocalCoefficients.wlf.par.chP (pointAt p) n V) g.val).trans
      ((dif_pos (hasDegree_iff_deg.1 deg).1).trans (congrArg trace (rep _ ⟨g.val, mem_gal _⟩ rfl)))

theorem artin : ∀ P ∈ cuspidal, ∀ (n : ℕ) (A : CharactersWithLocalConditions.G →* Matrix (Fin n) (Fin n) ℂ), (∀ᶠ g in 𝓝 1, A g = 1) →
    (∀ᶠ p in cofinite, P.HasTraces p 0 fun g => (A g).trace) → ∀ p, P.HasTraces p 0 fun g => (A g).trace := by
  intro P mem n A smooth almost p
  simp only [Parameter.HasTraces, mul_zero, pow_zero, div_one] at almost ⊢
  obtain ⟨R, -, -, traceR⟩ := Artin.exists_parameter A smooth
  refine fun i g deg => (Parameter.trace_eq_of_integral (fun j pos H => Artin.integral_fixedCount_eq
    (P.isLocallyConstant_trace p j).continuous (R.isLocallyConstant_trace p j).continuous fun m B even => ?_) deg).trans (traceR deg)
  obtain ⟨Q, mem', traceQ⟩ := even.exists_mem
  obtain ⟨S, sum, same, -⟩ := exists_product mem mem'
  have equation : ∃ N, (P.tensor Q).HasEquation N := by simpa only [Parameter.HasEquation, same] using exists_hasEquation sum
  have bounded := (isBounded_of_mem mem).tensor (isBounded_of_mem mem')
  obtain ⟨T, bounded', equation', traceT⟩ := Artin.exists_parameter
    ⟨⟨fun g => A g ⊗ₖ B g, by simp⟩, fun _ _ => by simp [mul_kronecker_mul]⟩ ((smooth.and even.smooth).mono fun g h => by simp [h])
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, trace_kronecker] at traceT
  have means := (Parameter.sameFactors_of_trace bounded bounded' (almost.mono fun q h j g deg => by
    rw [Parameter.trace_tensor, h j g deg, traceQ deg, traceT deg])).integral_eq equation equation' bounded bounded' p pos
  exact (PrimeAbove.integral_congr fun g deg => by rw [Parameter.trace_tensor, traceQ deg]).trans
    (means.trans (PrimeAbove.integral_congr fun g deg => by rw [traceT deg, traceR deg]))

end FontaineMazurTheory.Automorphy.Parameters
