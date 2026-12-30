import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentSpace

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra

namespace LieAux
variable {R : Type} [CommRing R] {X Y : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]

theorem exists_between {Ω Ω' : Type} [AddCommGroup Ω] [Module R Ω] [AddCommGroup Ω'] [Module R Ω'] (𝔇 : LieData X Ω) (𝔈 : LieData Y Ω')
    (φ : X ⟶ Y) [IsMonHom φ] : ∃ q : Ω' →ₗ[R] Ω, ∀ (S : Type) [CommRing S] [Algebra R S] (L : Ω →ₗ[R] S), 𝔈.i S (L ∘ₗ q) = 𝔇.i S L ≫ φ := by
  let : Module Rᵐᵒᵖ Ω := Module.compHom Ω ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R Ω := ⟨fun _ _ => rfl⟩
  have h0 : ∀ (S : Type) [CommRing S] [Algebra R S] (L : Ω →ₗ[R] S), ∃ l, 𝔈.i S l = 𝔇.i S L ≫ φ := fun S _ _ L =>
    (mem_range 𝔈 _).2 (by rw [← Category.assoc, origin_i, MonObj.one_comp])
  obtain ⟨m, hm⟩ := h0 (TrivSqZeroExt R Ω) (TrivSqZeroExt.inrHom R Ω)
  refine ⟨TrivSqZeroExt.sndHom R Ω ∘ₗ m, fun S _ _ L => ?_⟩
  obtain ⟨l, hl⟩ := h0 S L
  let L' : Ω →ₗ[R] DualNumber S := (TrivSqZeroExt.inrHom S S).restrictScalars R ∘ₗ L
  let a : TrivSqZeroExt R Ω →ₐ[R] DualNumber S := TrivSqZeroExt.liftEquivOfComm ⟨L', fun x y => TrivSqZeroExt.inr_mul_inr S (L x) (L y)⟩
  have ha : ∀ z, (a z).snd = L z.snd := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_def, TrivSqZeroExt.algebraMap_eq_inl']
  have ha' : ∀ x, a (TrivSqZeroExt.inr x) = TrivSqZeroExt.inr (L x) := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply]
  let b : S →ₐ[R] DualNumber S := IsScalarTower.toAlgHom R S (DualNumber S)
  have hb : ∀ s, (DualNumber.eps : DualNumber S) * b s = TrivSqZeroExt.inr s := fun s => by
    change DualNumber.eps * TrivSqZeroExt.inl s = _
    ext <;> simp
  have key : dualSpec a 1 ≫ 𝔇.i _ (TrivSqZeroExt.inrHom R Ω) = dualSpec b DualNumber.eps ≫ 𝔇.i S L := by
    rw [← i_natural, ← i_natural]
    congr 1
    refine LinearMap.ext fun w => ?_
    change 1 * a (TrivSqZeroExt.inr w) = DualNumber.eps * b (L w)
    rw [_root_.one_mul, ha', hb]
  have e : dualSpec a 1 ≫ 𝔈.i _ m = dualSpec b DualNumber.eps ≫ 𝔈.i S l := by
    rw [hm, hl, ← Category.assoc, ← Category.assoc, key]
  rw [← i_natural, ← i_natural] at e
  rw [← hl]
  congr 1
  refine LinearMap.ext fun w => ?_
  have e' : 1 * a (m w) = DualNumber.eps * b (l w) := LinearMap.congr_fun (𝔈.inj _ e) w
  rw [_root_.one_mul, hb] at e'
  exact (ha (m w)).symm.trans (congrArg TrivSqZeroExt.snd e')

variable {g g' : ℕ}

theorem trace_comm (𝔇 : LieData X (Fin g → R)) (𝔈 : LieData Y (Fin g' → R)) (p : X ⟶ Y) (i : Y ⟶ X) [IsMonHom p] [IsMonHom i]
    {D : Matrix (Fin g) (Fin g) R} {E : Matrix (Fin g') (Fin g') R} (hD : 𝔇.Induces (p ≫ i) (toLin' D)) (hE : 𝔈.Induces (i ≫ p) (toLin' E)) :
    D.trace = E.trace := by
  obtain ⟨dp, hp⟩ := exists_between 𝔇 𝔈 p
  obtain ⟨di, hi⟩ := exists_between 𝔈 𝔇 i
  have h1 : toLin' D = dp ∘ₗ di := eq_of_comp _ _ fun S _ _ L => 𝔇.inj S (by rw [hD, ← LinearMap.comp_assoc, hi, hp, Category.assoc])
  have h2 : toLin' E = di ∘ₗ dp := eq_of_comp _ _ fun S _ _ L => 𝔈.inj S (by rw [hE, ← LinearMap.comp_assoc, hp, hi, Category.assoc])
  rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, h1, h2, LinearMap.trace_comp_comm']

theorem trace_eq (𝔇 : LieData X (Fin g → R)) (𝔈 : LieData X (Fin g' → R)) (φ : X ⟶ X) [IsMonHom φ]
    {D : Matrix (Fin g) (Fin g) R} {E : Matrix (Fin g') (Fin g') R} (hD : 𝔇.Induces φ (toLin' D)) (hE : 𝔈.Induces φ (toLin' E)) :
    D.trace = E.trace :=
  trace_comm 𝔇 𝔈 φ (𝟙 X) (by rwa [Category.comp_id]) (by rwa [Category.id_comp])

theorem exists_matrix (𝔇 : LieData X (Fin g → R)) (φ : X ⟶ X) [IsMonHom φ] : ∃ D, 𝔇.Induces φ (toLin' D) := by
  obtain ⟨d, hd⟩ := exists_between 𝔇 𝔇 φ
  exact ⟨LinearMap.toMatrix' d, by rw [Matrix.toLin'_toMatrix']; exact hd⟩

end LieAux
open LieAux

theorem stLieTr : StLieTr := by
  intro K _ B
  obtain ⟨g, hg, -⟩ := dimension K B
  obtain ⟨𝔇⟩ := lie_free K B.X g hg
  have ex : ∀ φ : B.X ⟶ B.X, ∃ D, IsMonHom φ → 𝔇.Induces φ (toLin' D) := fun φ => by
    by_cases h : IsMonHom φ
    · exact (exists_matrix 𝔇 φ).imp fun _ hD _ => hD
    · exact ⟨0, fun h' => (h h').elim⟩
  choose D hD using ex
  refine ⟨fun φ => (D φ).trace, fun φ h k _ τ x => ⟨fun H => (H g 𝔇 _ (hD φ h)).symm, fun H g' 𝔈 E hE => ?_⟩, fun φ φ' h h' => ?_,
    fun B' p i hp hi g' 𝔈 E hE => (trace_comm 𝔇 𝔈 p i (hD _ inferInstance) hE).symm⟩
  · rw [H, trace_eq 𝔈 𝔇 φ hE (hD φ h)]
  · have : IsCommMonObj B.X := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
    have : IsMonHom (φ * φ') := by rw [Hom.mul_def]; infer_instance
    rw [← Matrix.trace_add]
    refine trace_eq 𝔇 𝔇 (φ * φ') (hD _ this) fun S _ _ l => ?_
    rw [map_add, LinearMap.comp_add, i_add, hD φ h, hD φ' h', MonObj.comp_mul]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
