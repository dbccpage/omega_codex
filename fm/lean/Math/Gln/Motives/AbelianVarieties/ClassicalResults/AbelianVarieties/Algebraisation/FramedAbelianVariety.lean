import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Main
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LineBundleOfMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules NeronModelInfra GoodReductionJacobian
open VersalFamily (Framed sp PP IsCoords)
open AppellHumbert₂ (CPt In IsEv IsAppellHumbertTrivialisation)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ThetaEmbeddingFramed

theorem frame_at {A : Scheme.{0}} {f : A ⟶ Spec (.of ℂ)} {𝓛 : A.Modules} {N : ℕ} (P : ProjPresentation 𝓛 f N) (x : CPt A) :
    ∃ (i : Fin (N + 1)) (U : A.Opens), In x U ∧ IsFrameOn (𝓛.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (P.σ i) : Γ(𝓛, U)) U := by
  obtain ⟨i, U, hx, h⟩ := P.exists_mem_isFrameOn (x default)
  refine ⟨i, U, fun p _ => by rw [Subsingleton.elim p default]; exact hx, fun W hW _ => ?_⟩
  have := h le_top hW
  rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp]

theorem exists_ev (h1 : AppellHumbert₂.StLine) (hc : VersalFamily.LCoords) {A : Scheme.{0}} {f : A ⟶ Spec (.of ℂ)} {𝓛 : A.Modules} {N : ℕ}
    (P : ProjPresentation 𝓛 f N) (x : CPt A) (θ : Fin (N + 1) → ℂ) (h : IsCoords (x ≫ P.toProj) θ) :
    ∃ ε, IsEv x 𝓛 ε ∧ ∀ i, ε ⊤ (P.σ i) = θ i := by
  obtain ⟨i, U, hx, hf⟩ := frame_at P x
  obtain ⟨ε, hε, -⟩ := h1.exists_ev hf hx
  obtain ⟨c, hθ⟩ := ((hc ℂ ℂ N).2.2.2 _ _ _ _ h (AppellHumbert₂.Lift.isCoords h1 P hε) rfl).1 rfl
  exact ⟨(c : ℂ) • ε, h1.smul hε c.ne_zero, fun j => (congrFun hθ j).symm⟩

variable {g n d : ℕ} (F : Frame g n d) {A : AppellHumbert₂.AV g} (u : AppellHumbert₂.Unif A) {𝓛 : A.A.Modules} (P : ProjPresentation 𝓛 A.f n)

theorem exists_isAppellHumbert (h1 : AppellHumbert₂.StLine) (hc : VersalFamily.LCoords) (hi : IsInvertible 𝓛) (hΩ : u.Ω = F.Ω)
    (h : ∀ z, IsCoords (u.e z ≫ P.toProj) (F.θ z)) :
    ∃ τ, IsAppellHumbertTrivialisation u 𝓛 ((d : ℂ) • 1) F.χ τ ∧ ∀ v i, τ v ⊤ (P.σ i) = F.θ v i := by
  choose τ hτ hθ using fun v => exists_ev h1 hc P (u.e v) (F.θ v) (h v)
  refine ⟨τ, ⟨hi, fun x y => ?_, F.norm, h1.triv_of isOpen_univ u.hol (fun v _ => hτ v) fun v _ => ?_, fun a v => ?_⟩, hθ⟩
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_left, inner_smul_right, map_natCast]
  · obtain ⟨i, U, hx, hf⟩ := frame_at P (u.e v)
    refine ⟨U, _, hf, hx, ((F.theta i).diff v).congr_of_eventuallyEq ?_⟩
    filter_upwards [(u.hol U 0).1.mem_nhds hx] with w hw
    exact ((hτ w).res ⊤ U le_top _ hw).trans (hθ w i)
  · obtain ⟨i, U, hx, hf⟩ := frame_at P (u.e v)
    have he : u.e (v + AppellHumbert₂.lat u.Ω a) = u.e v := congrArg Subtype.val ((u.eq_iff _ _).2 ⟨a, rfl⟩)
    have h' : IsEv (u.e v) 𝓛 (τ (v + AppellHumbert₂.lat u.Ω a)) := he ▸ hτ _
    have hne := h1.frame_ne hf hx (hτ v)
    have hs := h1.eq_smul hf hx (hτ v) h'
    rw [(hτ v).res ⊤ U le_top _ hx, hθ] at hne hs
    rw [h'.res ⊤ U le_top _ hx, hθ] at hs
    have ht := (F.theta i).shift a v
    rw [← hΩ] at ht
    rw [ht, mul_div_cancel_right₀ _ hne] at hs
    exact hs

theorem basis (h4 : AppellHumbert₂.StUnif) (h7 : AppellHumbert₂.StFunctor) (h9 : AppellHumbert₂.StSections) (a12 : AppellHumbert₂.StCount) (hd : 0 < d) (hn : n + 1 = d ^ g)
    (hΩ : u.Ω = F.Ω) {τ} (hA : IsAppellHumbertTrivialisation u 𝓛 ((d : ℂ) • 1) F.χ τ) (hθ : ∀ v i, τ v ⊤ (P.σ i) = F.θ v i) :
    IsSectionBasis A.f 𝓛 P.σ := by
  have key (c : Fin (n + 1) → ℂ) (v) : τ v ⊤ (∑ i, A.const (c i) • P.σ i) = (∑ i, c i • fun z => F.θ z i) v := by
    have hv := hA.triv.isEv v trivial
    rw [hv.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv.smul, h4.const (u.pt v), hθ]
    rfl
  refine ⟨fun c c' (h : ∑ i, A.const (c i) • P.σ i = ∑ i, A.const (c' i) • P.σ i) => funext ?_, fun s => ?_⟩
  · exact Fintype.linearIndependent_iffₛ.1 F.indep c c' (funext fun v => by rw [← key, ← key, h])
  · have hm : (fun v => τ v ⊤ s) ∈ Submodule.span ℂ (Set.range fun i v => F.θ v i) := by
      by_contra hx
      have := a12 g F.Ω d (n + 1 + 1) F.χ (Fin.cons (fun v => τ v ⊤ s) fun i v => F.θ v i) F.principal hd
        (fun a h0 => by simpa [h0] using F.norm a) (fun i => Fin.cases (hΩ ▸ h7.theta s hA) (fun j => F.theta j) i)
        (linearIndependent_finCons.2 ⟨F.indep, hx⟩)
      omega
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
    refine ⟨c, sub_eq_zero.1 (h9.eq_zero (∑ i, A.const (c i) • P.σ i - s) hA.inv fun x => ?_)⟩
    obtain ⟨v, rfl⟩ := u.surj x
    have hv := hA.triv.isEv v trivial
    refine ⟨τ v, hv, ?_⟩
    have := hv.add ⊤ (∑ i, A.const (c i) • P.σ i - s) s
    rw [sub_add_cancel, key, hc] at this
    exact right_eq_add.1 this

theorem nsmul_one {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
    (t : T ⟶ Spec (.of S)) (x : SchemeHomOver t f) : L.nsmul t 1 x = x := by
  rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_zero, L.one_mul]

theorem finComb_zero {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
    (t : T ⟶ Spec (.of S)) {m : ℕ} (x : Fin m → SchemeHomOver t f) : L.finComb t x (fun _ => 0) = L.one t := by
  let _ := L.pointGroup t
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact pow_zero _

theorem good_of (ho : VersalFamily.GoodLocusOpen₂) (Y : Framed g n ℂ) (hd : 0 < d) (hn : n + 1 = d ^ g) (h : VersalFamily.GoodAt d Y (algebraMap ℂ ℂ)) :
    VersalFamily.Good d Y := by
  have hu : IsUnit (d : ℂ) := (Nat.cast_ne_zero.2 hd.ne').isUnit
  obtain ⟨V, hV⟩ := ho g n d ℂ Y hn hu hd
  refine ⟨hu, fun k _ _ φ => (hV k φ).1 fun p _ => ?_⟩
  have h0 : sp (algebraMap ℂ ℂ) default ∈ V := (hV ℂ _).2 h (TopologicalSpace.Opens.mem_top default)
  change sp φ p ∈ V
  rwa [Subsingleton.elim (sp φ p) (sp (algebraMap ℂ ℂ) default)]

end ThetaEmbeddingFramed
open ThetaEmbeddingFramed

theorem sFramed : AppellHumbert₂.StLine → AppellHumbert₂.StUnif → AppellHumbert₂.StFunctor → AppellHumbert₂.StSections → AppellHumbert₂.StKernelIs → AppellHumbert₂.StCount → VersalFamily.LCoords → VersalFamily.GoodLocusOpen₂ →
    SFramed := by
  intro h1 h4 h7 h9 h11 a12 hc ho g n d F A u ι hd hn hι hf hΩ h
  obtain ⟨𝓛, P, hP, hM⟩ : ∃ (L : A.A.Modules) (𝔓 : L.ProjPresentation A.f n), 𝔓.toProj = ι ∧ IsInvertible L := by
    rw [← hf]
    obtain ⟨L, 𝔓, a, b⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial ι
    exact ⟨L, 𝔓, a, ⟨b⟩⟩
  subst hP
  obtain ⟨τ, hA, hθ⟩ := exists_isAppellHumbert F u P h1 hc hM hΩ h
  have hb := basis F u P h4 h7 h9 a12 hd hn hΩ hA hθ
  have hva : ClosedImmersionBySections 𝓛 A.f := ⟨n, P, hι⟩
  have hK := h11 g A u 𝓛 d F.χ τ hd (hΩ ▸ F.principal) hA
  refine ⟨{ A := A.A
            f := A.f
            L := A.L
            comm := A.comm
            bundle := A.bundle
            dim_fibre := A.dim
            P := fun _ => A.L.one _
            P_torsion := fun _ => nsmul_one A.L _ _
            P_indep := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
            P_span := fun _ _ _ _ Q hQ => ⟨fun _ => 0, (finComb_zero A.L _ _).trans (hQ.symm.trans (nsmul_one A.L _ Q))⟩
            pol := 𝓛
            pol_isInvertible := hM
            pol_veryAmple := hva
            pol_finrank := fun k _ _ x =>
              (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero A.L A.bundle 𝓛 hM
                hva).2.2.2 P.σ hb k x
            frame := P
            frame_isClosedImmersion := hι
            frame_basis := hb }, Iso.refl _, good_of ho _ hd hn fun y hy => (hK y).1 ?_, Category.id_comp _, ?_⟩
  · exact (Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed ℂ A.f A.L A.comm 𝓛 hM
      (RelativeGroupLaw.AlgPoints.ofPoint y)).1 hy
  · change (A.L.one (𝟙 _)).1 ≫ P.toProj = (u.pt 0).1 ≫ P.toProj
    rw [h4.zero u]
    exact congrArg (fun t => (A.L.one t).1 ≫ P.toProj) RiemannForm.specMap_algebraMap_self.symm

end AbelianMotives.ClassicalResults₂.SiegelFamily
