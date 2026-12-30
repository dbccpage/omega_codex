import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.AutomorphicRepresentations.StableSumOfImages
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Transport
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
namespace StandardAux
open AutomorphicRepresentationsGL (IsGK UnitaryMaximalCompact lieDerivativeAlong)
open RamanujanSelberg (GK GLFin)
open AutomorphicRepComparison (Fa IsIrreducibleAdelicSubquotient Fin' SubquotientReceivesModule IsIrreducibleArchimedeanSubquotient pl)
open AutomorphicRepComparison.StableSumOfImages (js_of_stb_of_le typ finiteDimensional_typ irr_exists eI_mem_typ)
open InducedModule (GLFunction)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties)
open InducedModule.AveragingAwayFromPlace (Tr eI exists_chi rt_mem_Tr_of_mem Tr_le eI_mem_Tr_and_map_eq_integral)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem mem_maximalCompact_iff_mem_unitaryGroup {k : GL (Fin n) 𝕜} : k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n) :=
  (Matrix.mem_unitaryGroup_iff').trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm

theorem isMod_of {P : Submodule ℂ (GLFunction n 𝕜)} (h : IsGK P) : IsMod P :=
  ⟨fun f hf => ⟨fun k hk => (h f hf).2.2.1 k (mem_maximalCompact_iff_mem_unitaryGroup.1 hk), fun X => (h f hf).2.2.2 X⟩,
    fun f hf => ⟨ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.smooth_iff.2 (h f hf).1, ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.fin_iff.2 (h f hf).2.1⟩⟩

def irreducibleGKModuleOfQuotient {N Q : Submodule ℂ (GLFunction n 𝕜)} (h : IsIrreducibleArchimedeanSubquotient N Q) : IrreducibleGKModule 𝕜 n where
  Q := Q
  N := N
  smooth := (isMod_of h.2.1).2
  irr := ⟨(isMod_of h.1).1, (isMod_of h.2.1).1, h.2.2.1, fun U s a b => h.2.2.2 U
    (fun f hf => ⟨(h.2.1 f (b hf)).1, (h.2.1 f (b hf)).2.1, fun k hk => (s f hf).1 k (mem_maximalCompact_iff_mem_unitaryGroup.2 hk), fun X => (s f hf).2 X⟩) a b⟩

theorem irr_sub {j : GLFin n 𝕜 →* GK K n} (pk : PlaceDerivativeProperties j) {W V : Submodule ℂ (Fa K n)} (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ)
    {P : Submodule ℂ (GLFunction n 𝕜)} (gP : IsGK P) (hinj : ∀ φ ∈ P, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), φ k = 0) → φ = 0) (hR : SubquotientReceivesModule W V j P) :
    ∃ (N Q : Submodule ℂ (GLFunction n 𝕜)) (L : GLFunction n 𝕜 →ₗ[ℂ] Fa K n), IsIrreducibleArchimedeanSubquotient N Q ∧ Adm W V j Q L ∧ ∀ f ∈ Q, L f ∈ W ↔ f ∈ N := by
  obtain ⟨L, ⟨g₀, hg, hgW⟩, hL'⟩ := hR
  have hL : Adm W V j P L := hL'
  replace hg : g₀ ∈ P := hg
  have jW := js_of_stb_of_le (I := V) pk hI.1 hI.2.2.1.le
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℂ (GLFunction n 𝕜), ∀ f, f ∈ N ↔ f ∈ P ∧ L f ∈ W := ⟨P ⊓ W.comap L, fun _ => Iff.rfl⟩
  have hLN : ∀ f ∈ P, L f ∈ W ↔ f ∈ N := fun f hf => ⟨fun h => (hN f).2 ⟨hf, h⟩, fun h => ((hN f).1 h).2⟩
  have gN : IsGK N := fun f hf => by
    obtain ⟨p, q⟩ := (hN f).1 hf
    obtain ⟨s1, s2, s3, s4⟩ := gP f p
    obtain ⟨-, t2, t3⟩ := hL f p
    refine ⟨s1, s2, fun k hk => (hN _).2 ⟨s3 k hk, ?_⟩, fun X => (hN _).2 ⟨s4 X, ?_⟩⟩
    · have := W.add_mem (t2 k hk) (jW.2.1 k hk _ q)
      rwa [sub_add_cancel] at this
    · have := W.add_mem (t3 X) (jW.2.2 X _ q)
      rwa [sub_add_cancel] at this
  have hgN : g₀ ∉ N := fun h => hgW ((hN _).1 h).2
  have hNP : N < P := lt_of_le_of_ne (fun f hf => ((hN f).1 hf).1) fun e => hgN (e ▸ hg)
  have cont : ∀ f ∈ P, Continuous f := fun f hf => LocalHarmonicAnalysis.Lr.F.continuous_of_smooth_on_generalLinear (gP f hf).1
  obtain ⟨χ, hχ, hk, he⟩ := exists_chi (UnitaryMaximalCompact 𝕜 (Fin n)) (cont g₀ hg) (gP g₀ hg).2.1
  have fdE : FiniteDimensional ℂ (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀) := (gP g₀ hg).2.1
  have hE : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀, SymplecticTransfer.rt k y ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀ := fun k hk y hy => by
    refine (Submodule.span_le.2 ?_ : Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀ ≤ (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀).comap (InducedModule.TypeSpaceFiniteDim.rtL k)) hy
    rintro _ ⟨d, hd, rfl⟩
    have e : InducedModule.TypeSpaceFiniteDim.rtL k (SymplecticTransfer.rt d g₀) = SymplecticTransfer.rt (k * d) g₀ := by
      funext x; simp [InducedModule.TypeSpaceFiniteDim.rtL_apply, SymplecticTransfer.rt, mul_assoc]
    show InducedModule.TypeSpaceFiniteDim.rtL k (SymplecticTransfer.rt d g₀) ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀
    rw [e]
    exact rt_mem_Tr_of_mem _ g₀ (mul_mem hk hd)
  obtain ⟨Fl, hFl, hc⟩ := InducedModule.TypeSpaceFiniteDim.rel_fin (UnitaryMaximalCompact 𝕜 (Fin n)) (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀) hE
  choose! c hc using hc
  have fd : FiniteDimensional ℂ (typ P Fl c) := finiteDimensional_typ hinj
  obtain ⟨Q, hQ, hirr⟩ := irr_exists (Pa := typ P Fl c) gN gP hNP fun U gU hNU hUQ => by
    obtain ⟨u, hu, hun⟩ := AutomorphicRepComparison.StableSumOfImages.star pk hI hF gU hNU hUQ gP hL hLN hg hgN hχ he
    have hm : eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ u ∈ U :=
      Tr_le _ U (fun d hd => (gU u hu).2.2.1 d hd) (eI_mem_Tr_and_map_eq_integral _ hχ (cont u (hUQ hu)) (gU u hu).2.1).1
    exact ⟨_, hm, eI_mem_typ hFl hχ hk hc (cont u (hUQ hu)) (hUQ hm), hun⟩
  exact ⟨N, Q, L, hirr, fun f hf => hL f (hQ hf), fun f hf => hLN f (hQ hf)⟩

theorem maps_of {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (he : RamanujanSelberg.IsAdelicModelComparison e) (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) {j' : GLFin n 𝕜 →* GK K n} (pk : PlaceDerivativeProperties j')
    (hj : ∀ x, e (j x) = j' x) {P : Submodule ℂ (GLFunction n 𝕜)} (gP : IsGK P) {χ : Fin n → 𝕜 → ℂ} (hP : P ≤ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ χ)
    (π : AutomorphicRepresentation.Rep K n) (hR : π.Receives j P) : ∃ c : IrreducibleGKModule 𝕜 n, HasNonzeroGKModuleMap j π.W π.V c.N c.Q := by
  obtain rfl : e.toMulEquiv.toMonoidHom.comp j = j' := MonoidHom.ext hj
  have H2 := AutomorphicRepComparison.e2 AutomorphicRepComparison.e0 K n e he
  obtain ⟨W, hW⟩ := H2.1 π.W
  obtain ⟨V, hV⟩ := H2.1 π.V
  have hI : IsIrreducibleAdelicSubquotient W V := ((H2.2 W V).2.1).1 (by rw [← hW, ← hV]; exact π.irr)
  have mW : ∀ φ, AutomorphicRepComparison.ModelTransport₂.pre e φ ∈ π.W ↔ φ ∈ W := fun φ => by rw [hW]; exact AutomorphicRepComparison.ModelTransport₂.pre_mem_pl_iff e
  have mV : ∀ φ, AutomorphicRepComparison.ModelTransport₂.pre e φ ∈ π.V ↔ φ ∈ V := fun φ => by rw [hV]; exact AutomorphicRepComparison.ModelTransport₂.pre_mem_pl_iff e
  have hF : ∀ φ ∈ V, Fin' φ := fun φ hφ => (AutomorphicRepComparison.e1 AutomorphicRepComparison.e0 K n e he φ).1.1 (π.aut _ ((mV φ).2 hφ)).toSmFin
  obtain ⟨N, Q, L, hirr, hL, hLN⟩ := irr_sub pk hI hF gP (fun φ hφ => AutomorphicRepComparison.StableSumOfImages.principalSeries_eq_zero_of_compact φ (hP hφ))
    ((((H2.2 W V).2.2 π hW hV).2.1 𝕜 j P).1 hR)
  obtain ⟨g, hg, hgN⟩ := SetLike.exists_of_lt hirr.2.2.1
  refine ⟨irreducibleGKModuleOfQuotient hirr, (AutomorphicRepComparison.ModelTransport₂.pre e).toLinearMap ∘ₗ L, ⟨g, hg, fun h => hgN ((hLN g hg).1 ((mW _).1 h))⟩,
    fun f hf => (mW _).2 ((hLN f (hirr.2.2.1.le hf)).2 hf), fun f hf => ⟨(mV _).2 (hL f hf).1, ?_⟩⟩
  rintro (k | X)
  · show AutomorphicRepComparison.ModelTransport₂.pre e (L (SymplecticTransfer.rt k.1 f)) - AutomorphicRepresentation.rt (j k.1) (AutomorphicRepComparison.ModelTransport₂.pre e (L f)) ∈ π.W
    rw [AutomorphicRepComparison.ModelTransport₂.rt_pre_eq_pre_rt, ← map_sub]
    exact (mW _).2 ((hL f hf).2.1 k.1 (mem_maximalCompact_iff_mem_unitaryGroup.1 k.2))
  · show AutomorphicRepComparison.ModelTransport₂.pre e (L (lieDerivativeAlong (.id _) X f)) - RamanujanSelberg.lie j X (AutomorphicRepComparison.ModelTransport₂.pre e (L f)) ∈ π.W
    rw [AutomorphicRepComparison.ModelTransport₂.lie_pre, ← map_sub]
    exact (mW _).2 ((hL f hf).2.2 X)
end StandardAux
open StandardAux

theorem standard : Standard := by
  intro F _ _ n
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  refine ⟨fun w a M hr => ?_, fun w a M hr => ?_⟩
  · obtain ⟨φ, ⟨β, b, ε, -, -, -, hM⟩, -⟩ := ((ArchimedeanWeilGroup.wAll.w3 F _ _ a n).1 (InfinitePlace.isReal_iff.1 w.2) _).1 hr
    subst hM
    have g : AutomorphicRepresentationsGL.IsGK (AutomorphicRepresentationsGL.realStandardModule β b ε) := AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β b ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
    have le : AutomorphicRepresentationsGL.realStandardModule β b ε ≤ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ (AutomorphicRepresentationsGL.realInducingCharacter β b ε) := fun f hf => ((ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.std_eq β b ε).le hf).1
    exact ⟨⟨_, isMod_of g, rfl⟩, maps_of he _ (InducedModule.SumOfImages.placeDerivativeProperties_real w) (RamanujanSelberg.AdelicModelIsomorphism.e_re he w) g le⟩
  · obtain ⟨φ, ⟨b, -, -, hM⟩, -⟩ := ((ArchimedeanWeilGroup.wAll.w3 F _ _ a n).2 (InfinitePlace.isComplex_iff.1 w.2) _).1 hr
    subst hM
    exact ⟨⟨_, isMod_of AutomorphicRepresentationsGL.Loc.isGK_span_prin, rfl⟩,
      maps_of he _ (InducedModule.SumOfImages.placeDerivativeProperties_complex w) (RamanujanSelberg.AdelicModelIsomorphism.e_co he w) AutomorphicRepresentationsGL.Loc.isGK_span_prin (AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite _).le⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
