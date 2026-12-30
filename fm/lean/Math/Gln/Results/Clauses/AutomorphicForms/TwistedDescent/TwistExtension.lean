import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false

open NumberField Function

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open Lift (U)

theorem Group.fin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (χ : G →* Circle) (hχ : Continuous χ) : ∃ m, 0 < m ∧ ∀ g, χ g ^ m = 1 := by
  obtain ⟨O, hO, oO, h1⟩ := mem_nhds_iff.1 (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oO.preimage hχ) (by simpa using h1)
  have : Finite (G ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  refine ⟨V.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun g => ?_⟩
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => ?_
  have := hO (hV (V.toSubgroup.pow_index_mem (g ^ n)))
  rw [map_pow, map_pow, ← pow_mul, mul_comm, pow_mul] at this
  simpa using this

theorem s_group (t : Tate) (c : St_clifford) : St_group := fun Z _ _ _ γ k K _ _ n r hγ onto hk hr irr inv => by
  have le : Gal K ≤ Gal k := IntermediateField.fixingSubgroup_le hk.1
  have op : IsOpen (Gal K : Set GQ) := K.fixingSubgroup_isOpen
  have : ((Gal K).subgroupOf (Gal k)).Normal := ⟨fun x hx g => hk.2 g g.2 x hx⟩
  have := QuotientGroup.discreteTopology (Subgroup.subgroupOf_isOpen (Gal k) _ op)
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := IsAlgClosure.isGalois ℚ _
  have : CompactSpace (Gal K) := isCompact_iff_compactSpace.1 ((Gal K).isClosed_of_isOpen op).isCompact
  let p := QuotientGroup.mk' ((Gal K).subgroupOf (Gal k))
  have hp (g : Gal k) : p g = 1 ↔ g.val ∈ Gal K := QuotientGroup.eq_one_iff g
  have cp : Continuous p := QuotientGroup.continuous_mk
  have cγ (F : Fld) : Continuous (γ.subgroupComap (Gal F)) := (hγ.comp continuous_subtype_val).subtype_mk _
  let δ := γ.subgroupComap (Gal k)
  obtain ⟨a, R, a1, ha, cR, hR, mul⟩ := c Z _ _ _ (p.comp δ) n r (Subgroup.comap_mono le) (op.preimage hγ)
    ((QuotientGroup.mk'_surjective _).comp (γ.subgroupComap_surjective _ onto)) (fun g => hp _) hr irr inv
  obtain ⟨b, cb, hb⟩ := t k (fun x y => a (p x) (p y)) ((continuous_of_discreteTopology (f := uncurry a)).comp (cp.prodMap cp))
    fun x y z => by rw [map_mul, map_mul, ha]
  have bl (x y : Gal k) (h : x.val ∈ Gal K) : b (x * y) = b x * b y := by rw [← hb, (hp x).2 h, (a1 _).1, one_mul]
  have br (x y : Gal k) (h : y.val ∈ Gal K) : b (x * y) = b x * b y := by rw [← hb, (hp y).2 h, (a1 _).2, one_mul]
  let χ : Gal K →* Circle := MonoidHom.mk' (fun x => (b (Subgroup.inclusion le x))⁻¹) fun x y => by rw [map_mul, bl _ _ x.2, mul_inv]
  have cχ : Continuous χ := (cb.comp (continuous_subtype_val.subtype_mk _)).inv
  obtain ⟨m, hm, fin⟩ := Group.fin χ cχ
  have mem (z : Circle) (A : U n) : (z : ℂ) • A.val ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Unitary.smul_mem_of_mem (Unitary.mem_iff_star_mul_self.2 (by rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one])) A.2
  refine ⟨χ.comp (γ.subgroupComap _), MonoidHom.mk' (fun g => ⟨_, mem (b (δ g))⁻¹ (R g)⟩) fun g h => Subtype.ext ?_, cχ.comp (cγ K),
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, MonoidHom.ext fun x => fin _⟩, fun g hg x y e => inv_inj.2 ?_,
    ((continuous_subtype_val.comp (cb.comp (cγ k)).inv).smul (continuous_subtype_val.comp cR)).subtype_mk _, fun x g e => ?_⟩
  · change _ = (_ • (R g).val) * (_ • (R h).val)
    rw [smul_mul_smul_comm, mul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul, ← mul_inv, ← hb, ← map_mul δ, mul_inv_rev]
    exact congrArg (fun z : Circle => (z : ℂ) • (R (g * h)).val) (inv_mul_cancel_right _ _).symm
  · refine mul_left_cancel (a := b ⟨γ g, hg⟩) ?_
    change _ * b ⟨γ y, le y.2⟩ = _ * b ⟨γ x, le x.2⟩
    rw [← br _ ⟨γ y, le y.2⟩ y.2, mul_comm (b _), ← bl ⟨γ x, le x.2⟩ _ x.2]
    refine congrArg b (Subtype.ext ?_)
    change γ g * γ y = γ x * γ g
    rw [← map_mul, ← map_mul, e, mul_assoc, mul_inv_cancel_left]
  · rw [← hR x g e]
    exact congrArg (fun s => (((b s)⁻¹ : Circle) : ℂ) • (R g).val) (Subtype.ext (congrArg γ e))

end MainClauses.ArithmeticGeometry.Twist
