import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.RiemannForm

namespace Pull

variable {A B C : Scheme.{0}}

theorem in_comp (φ : A ⟶ B) (x : CPt A) (U : B.Opens) : In (x ≫ φ) U ↔ In x (φ ⁻¹ᵁ U) := Iff.rfl

theorem val_comp (φ : A ⟶ B) (x : CPt A) (U : B.Opens) (a : Γ(B, U)) :
    val (x ≫ φ) U a = val x (φ ⁻¹ᵁ U) (φ.app U a) := by
  by_cases h : In (x ≫ φ) U
  · rw [val, val, dif_pos h, dif_pos ((in_comp φ x U).1 h), Scheme.Hom.comp_appLE]
    rfl
  · rw [val, val, dif_neg h, dif_neg (fun h' => h ((in_comp φ x U).2 h'))]

theorem isEv_push (h1 : StLine) (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε : SectionEvaluation₂ (pb φ 𝓛)} (hL : IsInvertible 𝓛)
    (hε : IsEv x (pb φ 𝓛) ε) : IsEv (x ≫ φ) 𝓛 (pushEv φ ε) where
  add U s t := by
    show ε _ (pullbackLocalSection φ (s + t)) = _
    rw [pullbackLocalSection_add]
    exact hε.add _ _ _
  smul U a s := by
    show ε _ (pullbackLocalSection φ (a • s)) = _
    rw [pullbackLocalSection_smul, val_comp]
    exact hε.smul _ _ _
  res U W h s hx := by
    show ε _ (pullbackLocalSection φ _) = _
    rw [← map_homOfLE_pullbackLocalSection]
    exact hε.res _ _ _ _ ((in_comp φ x W).1 hx)
  ne h0 := by
    obtain ⟨U, s, hs, hx⟩ := h1.exists_frame (x ≫ φ) hL
    exact h1.frame_ne (hs.pullbackLocalSection_monoidalV2 φ) ((in_comp φ x U).1 hx) hε
      (congrFun (congrFun h0 U) s)

theorem push_inj (h1 : StLine) (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε ε' : SectionEvaluation₂ (pb φ 𝓛)} (hL : IsInvertible 𝓛)
    (hε : IsEv x (pb φ 𝓛) ε) (hε' : IsEv x (pb φ 𝓛) ε') (h : pushEv φ ε = pushEv φ ε') : ε = ε' := by
  obtain ⟨U, s, hs, hx⟩ := h1.exists_frame (x ≫ φ) hL
  have hf := hs.pullbackLocalSection_monoidalV2 φ
  have hx' := (in_comp φ x U).1 hx
  have e : ε (φ ⁻¹ᵁ U) (pullbackLocalSection φ s) = ε' (φ ⁻¹ᵁ U) (pullbackLocalSection φ s) :=
    congrFun (congrFun h U) s
  have h2 := h1.eq_smul hf hx' hε' hε
  rw [e, div_self (h1.frame_ne hf hx' hε'), one_smul] at h2
  exact h2

theorem pull_spec (h1 : StLine) (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε : SectionEvaluation₂ 𝓛} (hL : IsInvertible 𝓛)
    (hε : IsEv (x ≫ φ) 𝓛 ε) : IsEv x (pb φ 𝓛) (pullEv φ x ε) ∧ pushEv φ (pullEv φ x ε) = ε := by
  have h : ∃ ε', IsEv x (pb φ 𝓛) ε' ∧ pushEv φ ε' = ε := by
    obtain ⟨U, s, hs, hx⟩ := h1.exists_frame (x ≫ φ) hL
    obtain ⟨η, hη, -⟩ := h1.exists_ev (hs.pullbackLocalSection_monoidalV2 φ) ((in_comp φ x U).1 hx)
    have hp := isEv_push h1 φ hL hη
    exact ⟨(ε U s / pushEv φ η U s) • η,
      h1.smul hη (div_ne_zero (h1.frame_ne hs hx hε) (h1.frame_ne hs hx hp)), (h1.eq_smul hs hx hp hε).symm⟩
  rw [pullEv, dif_pos h]
  exact h.choose_spec

theorem eq_pull (h1 : StLine) (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε : SectionEvaluation₂ 𝓛} {η : SectionEvaluation₂ (pb φ 𝓛)}
    (hL : IsInvertible 𝓛) (hη : IsEv x (pb φ 𝓛) η) (h : pushEv φ η = ε) : η = pullEv φ x ε := by
  subst h
  have h2 := pull_spec h1 φ hL (isEv_push h1 φ hL hη)
  exact push_inj h1 φ hL hη h2.1 h2.2.symm

theorem push_push {t : A ⟶ B} {φ : B ⟶ C} {ψ : A ⟶ C} (h : t ≫ φ = ψ) (𝓛 : C.Modules) (η : SectionEvaluation₂ (pb ψ 𝓛)) :
    pushEv φ (pushEv t (homEv ((pullbackComp t φ).app 𝓛 ≪≫ (pullbackCongr h).app 𝓛).hom η)) = pushEv ψ η := by
  subst h
  funext U s
  have e : ((pullbackComp t φ).app 𝓛 ≪≫ (pullbackCongr (rfl : t ≫ φ = t ≫ φ)).app 𝓛).hom =
      (pullbackComp t φ).hom.app 𝓛 := Category.comp_id _
  rw [e]
  exact congrArg (η (t ⁻¹ᵁ (φ ⁻¹ᵁ U))) (pullbackComp_hom_app_pullbackLocalSection t φ 𝓛 U s)

theorem hol_comp {g : ℕ} (φ : A ⟶ B) {e : E g → CPt A} (he : Hol e) : Hol fun v => e v ≫ φ := by
  intro U s
  have h := he (φ ⁻¹ᵁ U) (φ.app U s)
  refine ⟨h.1, ?_⟩
  have e1 : (fun v => val (e v ≫ φ) U s) = fun v => val (e v) (φ ⁻¹ᵁ U) (φ.app U s) :=
    funext fun v => val_comp φ (e v) U s
  show DifferentiableOn ℂ (fun v => val (e v ≫ φ) U s) _
  rw [e1]
  exact h.2

end Pull

open Pull in
theorem pull (h1 : StLine) : StPull where
  hol φ _ he := Pull.hol_comp φ he
  pull φ 𝓛 x ε hL hε := by
    have h := pull_spec h1 φ hL hε
    refine ⟨h.1, h.2, fun c hc => (eq_pull h1 φ hL (h1.smul h.1 hc) ?_).symm⟩
    exact congrArg (fun η : SectionEvaluation₂ 𝓛 => c • η) h.2
  push φ 𝓛 x ε hL hε := ⟨isEv_push h1 φ hL hε, (eq_pull h1 φ hL hε rfl).symm⟩
  triv_pull φ 𝓛 D e τ hL hD he hτ := by
    refine h1.triv_of hD he (fun v hv => (pull_spec h1 φ hL (hτ.isEv v hv)).1) fun v hv => ?_
    obtain ⟨U, s, hs, hx⟩ := h1.exists_frame (e v ≫ φ) hL
    refine ⟨φ ⁻¹ᵁ U, pullbackLocalSection φ s, hs.pullbackLocalSection_monoidalV2 φ, (in_comp φ _ U).1 hx, ?_⟩
    have ho := (hD.inter (Pull.hol_comp φ he U 0).1).mem_nhds ⟨hv, hx⟩
    refine DifferentiableOn.differentiableAt ((hτ.diff U s).congr fun w hw => ?_) ho
    exact congrFun (congrFun (pull_spec h1 φ hL (hτ.isEv w hw.1)).2 U) s
  triv_push φ 𝓛 D e τ hL hτ :=
    ⟨fun v hv => isEv_push h1 φ hL (hτ.isEv v hv), fun U s => hτ.diff (φ ⁻¹ᵁ U) (pullbackLocalSection φ s)⟩
  map φ 𝓛 𝓜 j x ε hL hM hε := by
    have h := pull_spec h1 φ hM hε
    refine eq_pull h1 φ hL (h1.iso ((Scheme.Modules.pullback φ).mapIso j) h.1) ?_
    funext U s
    exact (congrArg (pullEv φ x ε (φ ⁻¹ᵁ U)) (pullbackLocalSection_app φ j.hom s).symm).trans
      (congrFun (congrFun h.2 U) _)
  transport {A t φ} h 𝓛 x ε hL hε := by
    have hp := pull_spec h1 φ hL hε
    have hi := h1.iso (transportIso h 𝓛) hp.1
    have hL' : IsInvertible (pb φ 𝓛) := IsInvertible.pullback φ hL
    refine eq_pull h1 t hL' hi (eq_pull h1 φ hL (isEv_push h1 t hL' hi) ?_)
    exact (push_push h 𝓛 _).trans hp.2

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
