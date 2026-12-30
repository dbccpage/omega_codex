import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TorsionTranslationMultiplication
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.PasteSquares

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian

namespace WeilPairingPoints
variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (.of k))

theorem const_conj {M M' : A.Modules} (e : M ≅ M') {σ : M ⟶ M} {c : k} (h : RiemannForm.IsConstScalar f σ c) : RiemannForm.IsConstScalar f (e.inv ≫ σ ≫ e.hom) c :=
  fun U s => scalar_conj e σ _ h U s

theorem const_pullback {T T' N x U U' : A ⟶ A} (hx : x ≫ f = f) (hT : T ≫ N = N) (hT' : T' ≫ N = N) (E : x ≫ T' = T ≫ x) (F : x ≫ N = N ≫ x) (G : x ≫ U' = U ≫ x)
    (𝓛 : A.Modules) (β' : (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback U').obj 𝓛) ≅ (Scheme.Modules.pullback N).obj 𝓛) (c : k)
    (h : RiemannForm.IsConstScalar f (β'.symm ≪≫ (RiemannForm.transportIso hT' ((Scheme.Modules.pullback U').obj 𝓛)).symm ≪≫
      (Scheme.Modules.pullback T').mapIso β' ≪≫ RiemannForm.transportIso hT' 𝓛).hom c) :
    ∃ β : (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback U).obj ((Scheme.Modules.pullback x).obj 𝓛)) ≅ (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback x).obj 𝓛),
      RiemannForm.IsConstScalar f (β.symm ≪≫ (RiemannForm.transportIso hT ((Scheme.Modules.pullback U).obj ((Scheme.Modules.pullback x).obj 𝓛))).symm ≪≫
        (Scheme.Modules.pullback T).mapIso β ≪≫ RiemannForm.transportIso hT ((Scheme.Modules.pullback x).obj 𝓛)).hom c := by
  obtain ⟨β, e, he⟩ := commutator_pullback hT hT' E F G
    (fun M => Scheme.Modules.pullbackComp_pullbackCongr_pasteSquares_app T' N N hT' x x x T N N hT E F F M) 𝓛 β'
  exact ⟨β, (congrArg (RiemannForm.IsConstScalar f · c) he).mpr (const_conj f e (RiemannForm.isConstScalar_pullback_map k f x hx h))⟩

theorem value_pullback (L : RelativeGroupLaw k f) (x : A ⟶ A) (hx : x ≫ f = f) (𝓛 : A.Modules) (n : ℕ)
    (y z y' z' : RiemannForm.Pt f) (c : k) (hT : RiemannForm.translation f L y ≫ L.schemeNsmul n = L.schemeNsmul n)
    (E : x ≫ RiemannForm.translation f L y' = RiemannForm.translation f L y ≫ x) (F : x ≫ L.schemeNsmul n = L.schemeNsmul n ≫ x)
    (G : x ≫ RiemannForm.translation f L z' = RiemannForm.translation f L z ≫ x) (h : RiemannForm.IsLevelPairingValue f L 𝓛 n y' z' c) :
    RiemannForm.IsLevelPairingValue f L ((Scheme.Modules.pullback x).obj 𝓛) n y z c := by
  obtain ⟨hT', β', hβ'⟩ := h
  exact ⟨hT, const_pullback f hx hT hT' E F G 𝓛 β' c hβ'⟩
end WeilPairingPoints
open WeilPairingPoints

theorem pairing_pull : St_pairing_pull := by
  intro k _ _ A x 𝓛 n y z c hx _ _ hy _ h
  obtain ⟨-, hc, -, -⟩ := to_bundle.1 k A
  have hT : RiemannForm.translation A.X.hom (law A.X) (homAsPoint y) ≫ (law A.X).schemeNsmul n = (law A.X).schemeNsmul n :=
    RiemannForm.translation_comp_schemeNsmul_of_nsmul_eq_zero k A.X.hom (law A.X) hc (pt hc y) n ((nsmul_pt hc y n).2 hy)
  exact value_pullback A.X.hom (law A.X) x.left (Over.w x) 𝓛 n (homAsPoint y) (homAsPoint z) (homAsPoint (y ≫ x)) (homAsPoint (z ≫ x)) c hT (comp_translation x y) (comp_schemeNsmul x n) (comp_translation x z) h

end MainClauses.AbelianCuspForms
