import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Real Classical

namespace Tensor

variable {A : Scheme.{0}} {𝓛 𝓜 : A.Modules} {x : CPt A}

theorem in_inf {U V : A.Opens} (hU : In x U) (hV : In x V) : In x (U ⊓ V) :=
  fun _ hp => ⟨hU hp, hV hp⟩

theorem val_of_not {U : A.Opens} (h : ¬ In x U) (s : Γ(A, U)) : val x U s = 0 := dif_neg h

theorem ev_of_not {ε : SectionEvaluation₂ 𝓛} (hε : IsEv x 𝓛 ε) {U : A.Opens} (h : ¬ In x U) (s : Γ(𝓛, U)) : ε U s = 0 := by
  have := hε.smul U 1 s
  rwa [one_smul, val_of_not h, zero_mul] at this

theorem frames (h1 : StLine) (x : CPt A) (hL : IsInvertible 𝓛) (hM : IsInvertible 𝓜) :
    ∃ (W : A.Opens) (s : Γ(𝓛, W)) (t : Γ(𝓜, W)), IsFrameOn s W ∧ IsFrameOn t W ∧ In x W := by
  obtain ⟨U, s, hs, hU⟩ := h1.exists_frame x hL
  obtain ⟨V, t, ht, hV⟩ := h1.exists_frame x hM
  exact ⟨U ⊓ V, _, _, (hs.map (homOfLE inf_le_left)).mono inf_le_left,
    (ht.map (homOfLE inf_le_right)).mono inf_le_right, in_inf hU hV⟩

theorem rule_of_frame {ε : SectionEvaluation₂ 𝓛} {ε' : SectionEvaluation₂ 𝓜} {η : SectionEvaluation₂ (𝓛 ⊗ 𝓜)} (hε : IsEv x 𝓛 ε) (hε' : IsEv x 𝓜 ε')
    (hη : IsEv x (𝓛 ⊗ 𝓜) η) {W : A.Opens} {s₀ : Γ(𝓛, W)} {t₀ : Γ(𝓜, W)} (hs : IsFrameOn s₀ W) (ht : IsFrameOn t₀ W)
    (hW : In x W) (h : η W (tensorSections s₀ t₀) = ε W s₀ * ε' W t₀) (U : A.Opens) (s : Γ(𝓛, U)) (t : Γ(𝓜, U)) :
    η U (tensorSections s t) = ε U s * ε' U t := by
  by_cases hU : In x U
  · have hI := in_inf hU hW
    have l : U ⊓ W ≤ U := inf_le_left
    have r : U ⊓ W ≤ W := inf_le_right
    obtain ⟨a, ha, -⟩ := hs.existsUnique r r (𝓛.presheaf.map (homOfLE l).op s)
    obtain ⟨b, hb, -⟩ := ht.existsUnique r r (𝓜.presheaf.map (homOfLE l).op t)
    have ha' : a • 𝓛.presheaf.map (homOfLE r).op s₀ = 𝓛.presheaf.map (homOfLE l).op s := ha
    have hb' : b • 𝓜.presheaf.map (homOfLE r).op t₀ = 𝓜.presheaf.map (homOfLE l).op t := hb
    rw [← hη.res U _ l _ hI, ← hε.res U _ l _ hI, ← hε'.res U _ l _ hI, map_homOfLE_tensorSections, ← ha', ← hb',
      tensorSections_smul_left, tensorSections_smul_right, hη.smul, hη.smul, hε.smul, hε'.smul,
      ← map_homOfLE_tensorSections, hη.res W _ r _ hI, hε.res W _ r _ hI, hε'.res W _ r _ hI, h]
    ring
  · rw [ev_of_not hη hU, ev_of_not hε hU, zero_mul]

theorem spec (h1 : StLine) {ε : SectionEvaluation₂ 𝓛} {ε' : SectionEvaluation₂ 𝓜} (hL : IsInvertible 𝓛) (hM : IsInvertible 𝓜) (hε : IsEv x 𝓛 ε)
    (hε' : IsEv x 𝓜 ε') :
    IsEv x (𝓛 ⊗ 𝓜) (tensorEv x ε ε') ∧ ∀ U s t, tensorEv x ε ε' U (tensorSections s t) = ε U s * ε' U t := by
  have h : ∃ η, IsEv x (𝓛 ⊗ 𝓜) η ∧ ∀ U s t, η U (tensorSections s t) = ε U s * ε' U t := by
    obtain ⟨W, s, t, hs, ht, hW⟩ := frames h1 x hL hM
    obtain ⟨η, hη, h⟩ := h1.exists_ev (hs.tensorSections_monoidalV2 ht) hW
    have hη' := h1.smul hη (mul_ne_zero (h1.frame_ne hs hW hε) (h1.frame_ne ht hW hε'))
    refine ⟨_, hη', rule_of_frame hε hε' hη' hs ht hW ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, h, smul_eq_mul, mul_one]
  have e : tensorEv x ε ε' = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec

theorem smul (h1 : StLine) {ε : SectionEvaluation₂ 𝓛} {ε' : SectionEvaluation₂ 𝓜} (hL : IsInvertible 𝓛) (hM : IsInvertible 𝓜) (hε : IsEv x 𝓛 ε)
    (hε' : IsEv x 𝓜 ε') (c c' : ℂ) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    tensorEv x (c • ε) (c' • ε') = (c * c') • tensorEv x ε ε' := by
  obtain ⟨W, s, t, hs, ht, hW⟩ := frames h1 x hL hM
  obtain ⟨p, q⟩ := spec h1 hL hM hε hε'
  obtain ⟨p', q'⟩ := spec h1 hL hM (h1.smul hε hc) (h1.smul hε' hc')
  have n := h1.frame_ne hs hW hε
  have n' := h1.frame_ne ht hW hε'
  have e := h1.eq_smul (hs.tensorSections_monoidalV2 ht) hW p p'
  rw [q, q'] at e
  rw [e]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem unit (h1 : StLine) (x : CPt A) :
    IsEv x (𝟙_ A.Modules) (fun U s => val x U s) ∧ ∀ U, In x U → val x U (unitSection U) = 1 := by
  obtain ⟨ε, hε, h⟩ := h1.exists_ev (x := x) (isFrameOn_unitSection (X := A) (U := ⊤) ⊤) (fun _ _ => trivial)
  have h' : ∀ U, In x U → ε U (unitSection U) = 1 := fun U hU => by
    rw [← h, ← hε.res ⊤ U le_top _ hU, map_unitSection]
  have e : ε = fun U s => val x U s := by
    funext U s
    by_cases hU : In x U
    · have := hε.smul U s (unitSection U)
      rw [h' U hU, mul_one] at this
      exact (congrArg (ε U) (smul_unitSection (X := A) (U := U) s)).symm.trans this
    · exact (ev_of_not hε hU s).trans (val_of_not hU s).symm
  subst e
  exact ⟨hε, h'⟩

theorem pow (h1 : StLine) {ε : SectionEvaluation₂ 𝓛} (hL : IsInvertible 𝓛) (hε : IsEv x 𝓛 ε) (n : ℕ) :
    IsEv x (𝓛.tensorPow n) (powEv x ε n) ∧ (∀ U s, In x U → powEv x ε n U (tensorPowSection s n) = ε U s ^ n) ∧
    ∀ c : ℂ, c ≠ 0 → powEv x (c • ε) n = c ^ n • powEv x ε n := by
  induction n with
  | zero =>
    refine ⟨(unit h1 x).1, fun U s hU => ?_, fun c _ => ?_⟩
    · rw [pow_zero]
      exact (unit h1 x).2 U hU
    · rw [pow_zero, one_smul]
      rfl
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨p, q⟩ := spec h1 (hL.tensorPow_monoidalV2 n) hL i1 hε
    refine ⟨p, fun U s hU => ?_, fun c hc => ?_⟩
    · rw [pow_succ, ← i2 U s hU]
      exact q U _ s
    · have := smul h1 (hL.tensorPow_monoidalV2 n) hL i1 hε (c ^ n) c (pow_ne_zero n hc) hc
      rw [← i3 c hc, ← pow_succ] at this
      exact this

variable {g : ℕ} {D : Set (E g)} {e : E g → CPt A}

theorem triv_tensor (h1 : StLine) {τ : E g → SectionEvaluation₂ 𝓛} {τ' : E g → SectionEvaluation₂ 𝓜} (hL : IsInvertible 𝓛) (hM : IsInvertible 𝓜)
    (hD : IsOpen D) (he : Hol e) (hτ : TrivOn D e 𝓛 τ) (hτ' : TrivOn D e 𝓜 τ') :
    TrivOn D e (𝓛 ⊗ 𝓜) fun v => tensorEv (e v) (τ v) (τ' v) := by
  refine h1.triv_of hD he (fun v hv => (spec h1 hL hM (hτ.isEv v hv) (hτ'.isEv v hv)).1) fun v hv => ?_
  obtain ⟨W, s, t, hs, ht, hW⟩ := frames h1 (e v) hL hM
  refine ⟨W, _, hs.tensorSections_monoidalV2 ht, hW, ?_⟩
  have hn : D ∩ {v | In (e v) W} ∈ nhds v := (hD.inter (he W 0).1).mem_nhds ⟨hv, hW⟩
  have hd : DifferentiableOn ℂ (fun w => τ w W s * τ' w W t) (D ∩ {v | In (e v) W}) := (hτ.diff W s).mul (hτ'.diff W t)
  exact (hd.congr fun w hw => (spec h1 hL hM (hτ.isEv w hw.1) (hτ'.isEv w hw.1)).2 W s t).differentiableAt hn

theorem triv_pow (h1 : StLine) {τ : E g → SectionEvaluation₂ 𝓛} (hL : IsInvertible 𝓛) (hD : IsOpen D) (he : Hol e)
    (hτ : TrivOn D e 𝓛 τ) (n : ℕ) : TrivOn D e (𝓛.tensorPow n) fun v => powEv (e v) (τ v) n := by
  induction n with
  | zero => exact ⟨fun v _ => (unit h1 (e v)).1, fun U s => (he U s).2.mono Set.inter_subset_right⟩
  | succ n ih => exact triv_tensor h1 (hL.tensorPow_monoidalV2 n) hL hD he ih hτ

end Tensor

theorem tensor (h1 : StLine) : StTensor where
  tensor hL hM hε hε' := ⟨(Tensor.spec h1 hL hM hε hε').1, (Tensor.spec h1 hL hM hε hε').2, Tensor.smul h1 hL hM hε hε'⟩
  pow n hL hε := Tensor.pow h1 hL hε n
  triv_tensor hL hM hD he hτ hτ' := Tensor.triv_tensor h1 hL hM hD he hτ hτ'
  triv_pow n hL hD he hτ := Tensor.triv_pow h1 hL hD he hτ n

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
