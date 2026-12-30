import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.BlowUps.Main
import Gln.AlgebraicGeometry.Flattening.Monomorphism
import Gln.Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory MainClauses.ArithmeticGeometry

namespace MainClauses.ArithmeticGeometry.Proper

theorem isCartier_iff {X : Scheme.{0}} (I : X.IdealSheafData) : FlatteningTheory.IsCartier I ↔ Hironaka.IsEffectiveCartier I :=
  forall_congr' fun _ => exists_congr fun _ => ⟨fun ⟨h, a, ha, e⟩ => ⟨a, h, ha, e⟩, fun ⟨a, h, ha, e⟩ => ⟨h, a, ha, e⟩⟩

theorem isBlowup_of {X X' : Scheme.{0}} {b : X' ⟶ X} {I : X.IdealSheafData} (h : Hironaka.IsBlowup b I) : FlatteningTheory.IsBlowup I b :=
  ⟨(isCartier_iff _).2 h.1, fun T g hg => h.2 T g ((isCartier_iff _).1 hg)⟩

theorem isIntegral_of_isBlowup {X X' : Scheme.{0}} [IsIntegral X] [Nonempty X'] {b : X' ⟶ X} {I : X.IdealSheafData}
    (h : FlatteningTheory.IsBlowup I b) : IsIntegral X' := by
  let U : X.Opens := I.support.compl
  have : IsIso (b ∣_ U) := ((BlowUps.blowup X I).2 X' b h).2.1 U disjoint_compl_left
  obtain ⟨_, _⟩ := FlatteningTheory.Mono.cart (U := b ⁻¹ᵁ U) h.cartier (by
    rw [Scheme.IdealSheafData.support_comap]; ext x; simp [U])
  have hd : DenseRange (b ⁻¹ᵁ U).ι := (b ⁻¹ᵁ U).ι.denseRange
  have : Nonempty (b ⁻¹ᵁ U).toScheme := hd.nonempty
  have : IsIntegral (b ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion (b ∣_ U ≫ U.ι)
  have := IsSchemeTheoreticallyDominant.isReduced (b ⁻¹ᵁ U).ι
  have : IrreducibleSpace X' := (irreducibleSpace_def X').2 (by
    rw [Set.top_eq_univ, ← hd.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ (b ⁻¹ᵁ U).ι.continuous.continuousOn).closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced X'

theorem projective_structMap {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (s : Hironaka.BlowupSeq X) {f : X ⟶ Spec (.of k)}
    (hf : Resolution.IsProjective f) (i : ℕ) : i ≤ s.length → Nonempty (s.obj i) →
    IsIntegral (s.obj i) ∧ Resolution.IsProjective (s.structMap i ≫ f) := by
  induction i with
  | zero =>
    intro _ _
    obtain ⟨n, e, _, rfl⟩ := hf
    rw [s.structMap_zero]
    exact ⟨isIntegral_of_isOpenImmersion s.isoZero.hom, n, s.isoZero.hom ≫ e, inferInstance, Category.assoc _ _ _⟩
  | succ i ih =>
    intro hi hn
    obtain ⟨_, hp⟩ := ih (Nat.le_of_succ_le hi) (hn.map (s.blowupMap i))
    have hb := isBlowup_of (s.isBlowup_blowupMap i hi)
    have := isIntegral_of_isBlowup hb
    rw [s.structMap_succ, Category.assoc]
    exact ⟨this, (SchemeModifications.isHProjective_iff _).1 (BlowUps.bp k _ _ _ _ _ ((SchemeModifications.isHProjective_iff _).2 hp) hb)⟩

theorem projective_topMap {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (s : Hironaka.BlowupSeq X) {f : X ⟶ Spec (.of k)} :
    Nonempty s.top → Resolution.IsProjective f → IsIntegral s.top ∧ Resolution.IsProjective (s.topMap ≫ f) :=
  fun hn hf => projective_structMap s hf _ le_rfl hn

end MainClauses.ArithmeticGeometry.Proper
