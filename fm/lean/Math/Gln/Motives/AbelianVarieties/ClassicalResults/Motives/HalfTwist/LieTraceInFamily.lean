import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.LieTrace

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.OriginCotangentSpace LieAux

theorem LieAux.exists_free (R : Type) [CommRing R] [IsLocalRing R] (X : Over (Spec (.of R))) [GrpObj X] [Smooth X.hom] :
    ∃ g : ℕ, Nonempty (LieData X (Fin g → R)) := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth X.hom (origin X (IsLocalRing.closedPoint R))
  obtain rfl : U = ⊤ := by
    refine (IsLocalRing.closed_point_mem_iff (R := R)).1 ?_
    have h : origin X ≫ X.hom = 𝟙 _ := (Over.w (1 : specAlongRingHom (RingHom.id R) ⟶ X)).trans (Spec.map_id _)
    have h' : X.hom (origin X (IsLocalRing.closedPoint R)) = IsLocalRing.closedPoint R := congr($h (IsLocalRing.closedPoint R))
    have := e hx
    rw [← h']; exact this
  let φ : CommRingCat.of R ⟶ Γ(X.left, V) := (Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appLE ⊤ V e
  have hφ : hV.fromSpec ≫ X.hom = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom hU hV e, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  have hs' : φ.hom.IsStandardSmooth :=
    hs.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv).isStandardSmooth
  let : Algebra R Γ(X.left, V) := φ.hom.toAlgebra
  have : Algebra.IsStandardSmooth R Γ(X.left, V) := hs'.toAlgebra
  obtain ⟨ε, hε⟩ := exists_augmentation X (A := Γ(X.left, V)) hV.fromSpec hφ (by rw [hV.range_fromSpec]; exact hx)
  have : Nontrivial Γ(X.left, V) := ε.toRingHom.domain_nontrivial
  have : Module.Finite Γ(X.left, V) Ω[Γ(X.left, V)⁄R] := inferInstance
  obtain ⟨d, hd⟩ := universal_of_basis ε (Module.finBasis _ _)
  exact ⟨_, lieData_of_universal X (A := Γ(X.left, V)) hV.fromSpec hφ ε hε d hd⟩

theorem LieAux.exists_base {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X] (Φ : X ⟶ X) [IsMonHom Φ] :
    ∃ (Y : Over (Spec (.of S))) (_ : GrpObj Y) (pr : Y.left ⟶ X.left) (φ : Y ⟶ Y), IsBaseChange f X Y pr ∧ IsMonHom φ ∧ φ.left ≫ pr = pr ≫ Φ.left := by
  obtain ⟨G, h⟩ := exists_baseChange f X
  obtain ⟨φ, hφ, -⟩ := (base_hom R S f X X _ _ _ _ h h).2.1 Φ
  exact ⟨_, G, _, φ, h, h.isMonHom h Φ φ hφ, hφ⟩

theorem stLieConst : StLieConst := by
  intro S O _ _ _ f 𝒴 Φ hΦ
  obtain ⟨X, _, q, Ψ, hX, hΨ, eΨ⟩ := exists_base f 𝒴.X Φ
  have : Smooth X.hom := MorphismProperty.of_isPullback (P := @Smooth) hX.isPullback 𝒴.smooth
  obtain ⟨g, ⟨𝔇⟩⟩ := exists_free O X
  obtain ⟨D, hD⟩ := exists_matrix 𝔇 Ψ
  refine ⟨D.trace, fun K k _ _ ψ τ h B pr φ e hB hφ eφ g' 𝔈 E hE => ?_⟩
  obtain ⟨X', _, q', Ψ', hX', -, eΨ'⟩ := exists_base h X Ψ
  obtain ⟨B', _, pr', φ', hB', -, eφ'⟩ := exists_base τ B.X φ
  obtain ⟨𝔇', h𝔇⟩ := lie_base O k h X X' q' g 𝔇 hX'
  obtain ⟨𝔈', h𝔈⟩ := lie_base K k τ B.X B' pr' g' 𝔈 hB'
  have b1 : IsBaseChange (h.comp f) 𝒴.X X' (q' ≫ q) := base_change.2 _ _ _ _ _ _ _ _ _ _ hX hX'
  have b2 : IsBaseChange (h.comp f) 𝒴.X B' (pr' ≫ pr) := e ▸ base_change.2 _ _ _ _ _ _ _ _ _ _ hB hB'
  obtain ⟨p, hp, -⟩ := (base_hom _ _ _ _ _ _ _ _ _ b1 b2).2.1 Φ
  obtain ⟨i, hi, -⟩ := (base_hom _ _ _ _ _ _ _ _ _ b2 b1).2.1 (𝟙 _)
  have := b1.isMonHom b2 _ p hp
  have := b2.isMonHom b1 _ i hi
  replace hi : i.left ≫ q' ≫ q = pr' ≫ pr := hi.trans (Category.comp_id _)
  have e1 : Ψ' = p ≫ i := b1.hom_ext (by
    rw [Over.comp_left, Category.assoc, hi, hp, ← Category.assoc, eΨ', Category.assoc, eΨ, Category.assoc])
  have e2 : φ' = i ≫ p := b2.hom_ext (by
    rw [Over.comp_left, Category.assoc, hp, ← Category.assoc i.left, hi, ← Category.assoc, eφ', Category.assoc, eφ, Category.assoc])
  have := trace_comm 𝔇' 𝔈' p i (e1 ▸ h𝔇 Ψ Ψ' D eΨ' hD) (e2 ▸ h𝔈 φ φ' E eφ' hE)
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum] using this.symm

end AbelianMotives.ClassicalResults₂.HalfTwist₂
