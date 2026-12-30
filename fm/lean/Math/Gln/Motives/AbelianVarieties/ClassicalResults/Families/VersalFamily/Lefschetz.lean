import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.ClosedImmersionBySections
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.LefschetzTangent
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.LefschetzPoints

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem lefschetz_three_of_points
    (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 3 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (hpts : ∀ a b : Spec (CommRingCat.of k) ⟶ A, a ≫ f = 𝟙 _ → b ≫ f = 𝟙 _ → a ≠ b →
      ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
        Scheme.Modules.pullbackSection a s = 0 ∧ Scheme.Modules.pullbackSection b s ≠ 0) :
    Scheme.Modules.ClosedImmersionBySections 𝓝 f := by
  obtain ⟨N₀, σ, U, hU, hfr⟩ :=
    exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
      k f L hc hA 𝓛₀ h𝓛₀ hpos n (by omega) 𝓝 e
  have h𝓝 : Scheme.Modules.IsInvertible 𝓝 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨V, hx, ⟨i⟩⟩ := (h𝓛₀.tensorPow_monoidalV2 n).exists_trivialization x
    exact ⟨V, hx, ⟨(Scheme.Modules.pullback V.ι).mapIso e ≪≫ i⟩⟩
  haveI : IsProper f := hA.proper
  have hfin := Scheme.Modules.IsInvertible.finite_sections_of_isProper k f 𝓝 h𝓝
  have hne : Nonempty A := by
    obtain ⟨a, -⟩ := (hA.connectedFibres ⟨⊥, Ideal.isPrime_bot⟩).nonempty
    exact ⟨a⟩
  obtain ⟨N, 𝔓, hσ⟩ :=
    Scheme.Modules.exists_projPresentation_isSectionBasis_of_finite_sections_of_forall_exists_isFrameOn
      k f hne 𝓝 h𝓝 hfin (fun x => by
        have hx : x ∈ (iSup U : A.Opens) := by rw [hU]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨σ i, U i, hi, hfr i⟩)
  refine ⟨N, 𝔓, ?_⟩
  exact isClosedImmersion_of_isProper_of_forall_dualNumber_comp_eq k f (ProjSpace.π k N) 𝔓.toProj
    𝔓.toProj_π
    (fun P Q hP hQ h =>
      Scheme.Modules.ProjPresentation.eq_of_comp_toProj_eq_of_isSectionBasis_of_forall_exists_pullbackSection
        k f 𝓝 𝔓 hσ hpts
        (fun P' hP' hP0 => lefschetz_tangent k h2 f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e P' hP' hP0)
        P Q hP hQ h)

theorem lefschetz_three
    (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 3 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n) :
    Scheme.Modules.ClosedImmersionBySections 𝓝 f :=
  lefschetz_three_of_points k h2 f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e
    (fun a b ha hb hab => lefschetz_points k f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e a b ha hb hab)

end AbelianMotives.ClassicalResults₂.VersalFamily
