import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.CartanHilbertSchmidtNorm

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

open Cartan

theorem st_cartan : St_Zar → St_Compact → St_Sqrt → St_Cartan := by
  intro Z K S n _ _ H C hH hA hC cC
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp cC
  obtain ⟨q, hq, hqc⟩ := K.form ((Units.coeHom (Matrix n n ℂ)).comp C.subtype) (Units.continuous_val.comp continuous_subtype_val)
  obtain ⟨q, rfl⟩ := hq.isUnit
  obtain ⟨r, -, hr, rfl, -⟩ := S n ⊤ (fun _ _ => trivial) q trivial hq
  have hr' : star r = r := Units.ext hr.1
  have hcl : IsClosed (H : Set (GL n ℂ)) := by
    rw [← Set.Subset.antisymm hH (subset_zariskiClosureGL _)]; exact Z.isClosed _
  have hD : IsCompact {y : GL n ℂ | y * r ∈ H ∧ G y ≤ G r⁻¹} :=
    Z.compact _ (G r⁻¹ + 1) ((hcl.preimage (continuous_id.mul continuous_const)).inter (isClosed_le continuous_G continuous_const))
      fun g hg i j => bound hg.2 i j
  obtain ⟨y, hy, hmin⟩ := hD.exists_isMinOn ⟨r⁻¹, by simp, le_rfl⟩ continuous_G.continuousOn
  have hm : ∀ g ∈ H, G y ≤ G (g * y) := fun g hg => by
    by_cases h : G (g * y) ≤ G r⁻¹
    · exact hmin ⟨by rw [mul_assoc]; exact H.mul_mem hg hy.1, h⟩
    · exact hy.2.trans (not_le.mp h).le
  refine ⟨y * r, hy.1, fun c hc => ?_⟩
  have hc' : star c * (r * r) * c = r * r := Units.ext (hqc ⟨c, hc⟩)
  have hu : star (r * c * r⁻¹) * (r * c * r⁻¹) = 1 := by
    rw [star_mul, star_mul, star_inv, hr']
    calc _ = r⁻¹ * (star c * (r * r) * c) * r⁻¹ := by group
      _ = 1 := by rw [hc']; group
  have hky : G (y * r * c * (y * r)⁻¹ * y) = G y := by
    rw [← G_right hu y]; congr 1; group
  have hk : y * r * c * (y * r)⁻¹ ∈ H := H.mul_mem (H.mul_mem hy.1 (hC hc)) (H.inv_mem hy.1)
  generalize y * r * c * (y * r)⁻¹ = k at hky hk ⊢
  obtain ⟨k', hk', e⟩ := hA k hk
  obtain rfl : k' = star k := Units.ext e
  have hp : (star k * k).val.PosDef :=
    Matrix.PosDef.conjTranspose_mul_self k.val (Matrix.mulVec_injective_of_isUnit k.isUnit)
  obtain ⟨s, hs, ps, es, -⟩ := S n H hH _ (H.mul_mem hk' hk) hp
  obtain ⟨t, ht, pt, rfl, -⟩ := S n H hH _ hs ps
  have hs' : star (t * t) = t * t := Units.ext ps.1
  have h1 : t * t = 1 := sq_eq_one (Units.ext pt.1) ((G_left (by rw [hs', es]) y).trans hky) (hm t ht)
  rw [h1, one_mul] at es
  exact congrArg Units.val es.symm

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
