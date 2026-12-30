import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Filter Topology
open scoped Classical

namespace Line

variable {A : Scheme.{0}} {g : ℕ} {𝓛 𝓜 : A.Modules} {x : CPt A} {U V W : A.Opens}

theorem in_mono (h : W ≤ U) (hx : In x W) : In x U := fun p hp => h (hx hp)

theorem in_inf (hU : In x U) (hV : In x V) : In x (U ⊓ V) := fun _ hp => ⟨hU hp, hV hp⟩

theorem val_of_not (h : ¬ In x U) (a : Γ(A, U)) : val x U a = 0 := dif_neg h

theorem val_add (a b : Γ(A, U)) : val x U (a + b) = val x U a + val x U b := by
  by_cases h : In x U
  · simp only [val, dif_pos h, map_add]
  · simp only [val_of_not h, add_zero]

theorem val_mul (a b : Γ(A, U)) : val x U (a * b) = val x U a * val x U b := by
  by_cases h : In x U
  · simp only [val, dif_pos h, map_mul]
  · simp only [val_of_not h, mul_zero]

theorem val_one (h : In x U) : val x U 1 = 1 := by
  simp only [val, dif_pos h, map_one]

theorem val_res (h : W ≤ U) (hx : In x W) (a : Γ(A, U)) :
    val x W (A.presheaf.map (homOfLE h).op a) = val x U a := by
  have e : x.appLE W ⊤ hx (A.presheaf.map (homOfLE h).op a) = x.appLE U ⊤ (in_mono h hx) a := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  simp only [val, dif_pos hx, dif_pos (in_mono h hx), e]

theorem res_res (h : W ≤ V) (h' : V ≤ U) (s : Γ(𝓛, U)) :
    𝓛.presheaf.map (homOfLE h).op (𝓛.presheaf.map (homOfLE h').op s) = 𝓛.presheaf.map (homOfLE (h.trans h')).op s := by
  rw [← CategoryTheory.comp_apply, ← 𝓛.presheaf.map_comp]
  rfl

theorem ev_of_not {ε : SectionEvaluation₂ 𝓛} (hε : IsEv x 𝓛 ε) (h : ¬ In x U) (s : Γ(𝓛, U)) : ε U s = 0 := by
  have := hε.smul U 1 s
  rwa [one_smul, val_of_not h, zero_mul] at this

def coef {s : Γ(𝓛, U)} (hs : IsFrameOn s U) (V : A.Opens) (t : Γ(𝓛, V)) : Γ(A, V ⊓ U) :=
  ((hs (W := V ⊓ U) inf_le_right inf_le_right).2 (𝓛.presheaf.map (homOfLE inf_le_left).op t)).choose

theorem coef_spec {s : Γ(𝓛, U)} (hs : IsFrameOn s U) (V : A.Opens) (t : Γ(𝓛, V)) :
    coef hs V t • 𝓛.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op s =
      𝓛.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op t :=
  ((hs (W := V ⊓ U) inf_le_right inf_le_right).2 (𝓛.presheaf.map (homOfLE inf_le_left).op t)).choose_spec

theorem coef_eq {s : Γ(𝓛, U)} (hs : IsFrameOn s U) (V : A.Opens) (t : Γ(𝓛, V)) (c : Γ(A, V ⊓ U))
    (hc : c • 𝓛.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op s =
      𝓛.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op t) : coef hs V t = c :=
  (hs (W := V ⊓ U) inf_le_right inf_le_right).1 ((coef_spec hs V t).trans hc.symm)

theorem ev_eq {s : Γ(𝓛, U)} (hs : IsFrameOn s U) (hx : In x U) {ε : SectionEvaluation₂ 𝓛} (hε : IsEv x 𝓛 ε) (V : A.Opens) (t : Γ(𝓛, V)) :
    ε V t = val x (V ⊓ U) (coef hs V t) * ε U s := by
  by_cases h : In x V
  · have h' := in_inf h hx
    rw [← hε.res V (V ⊓ U) inf_le_left t h', ← coef_spec hs V t, hε.smul, hε.res U (V ⊓ U) inf_le_right s h']
  · rw [ev_of_not hε h, val_of_not (fun h' => h (in_mono inf_le_left h')), zero_mul]

theorem exists_frame (x : CPt A) (h : IsInvertible 𝓛) : ∃ (U : A.Opens) (s : Γ(𝓛, U)), IsFrameOn s U ∧ In x U := by
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
  obtain ⟨U, s, hU, hs⟩ := h.exists_isFrameOn (x p)
  refine ⟨U, s, hs, fun q _ => ?_⟩
  have : q = p := Subsingleton.elim (α := PrimeSpectrum ℂ) q p
  subst this
  exact hU

theorem exists_ev {s : Γ(𝓛, U)} (hs : IsFrameOn s U) (hx : In x U) : ∃ ε, IsEv x 𝓛 ε ∧ ε U s = 1 := by
  have h1 : val x (U ⊓ U) (coef hs U s) = 1 := by
    rw [coef_eq hs U s 1 (one_smul _ _), val_one (in_inf hx hx)]
  refine ⟨fun V t => val x (V ⊓ U) (coef hs V t), ⟨fun V t t' => ?_, fun V a t => ?_, fun V W h t hW => ?_, fun h0 => ?_⟩, h1⟩
  · rw [coef_eq hs V (t + t') (coef hs V t + coef hs V t') (by rw [add_smul, coef_spec, coef_spec, map_add]), val_add]
  · by_cases h : In x V
    · rw [coef_eq hs V (a • t) (A.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op a * coef hs V t)
        (by rw [mul_smul, coef_spec, Scheme.Modules.map_smul]), val_mul, val_res _ (in_inf h hx)]
    · rw [val_of_not h, val_of_not (fun h' => h (in_mono inf_le_left h')), zero_mul]
  · have hle : W ⊓ U ≤ V ⊓ U := inf_le_inf_right U h
    rw [coef_eq hs W _ (A.presheaf.map (homOfLE hle).op (coef hs V t)) ?_, val_res _ (in_inf hW hx)]
    have := congrArg (𝓛.presheaf.map (homOfLE hle).op) (coef_spec hs V t)
    rw [Scheme.Modules.map_smul, res_res, res_res] at this
    rw [res_res]
    exact this
  · have : val x (U ⊓ U) (coef hs U s) = 0 := congrFun (congrFun h0 U) s
    exact one_ne_zero (h1.symm.trans this)

theorem frame_ne {s : Γ(𝓛, U)} {ε : SectionEvaluation₂ 𝓛} (hs : IsFrameOn s U) (hx : In x U) (hε : IsEv x 𝓛 ε) : ε U s ≠ 0 := by
  intro h0
  apply hε.ne
  funext V t
  rw [ev_eq hs hx hε V t, h0, mul_zero]
  rfl

theorem smul_app (c : ℂ) (ε : SectionEvaluation₂ 𝓛) (V : A.Opens) (t : Γ(𝓛, V)) : (c • ε) V t = c * ε V t := rfl

theorem eq_smul {s : Γ(𝓛, U)} {ε ε' : SectionEvaluation₂ 𝓛} (hs : IsFrameOn s U) (hx : In x U) (hε : IsEv x 𝓛 ε) (hε' : IsEv x 𝓛 ε') :
    ε' = (ε' U s / ε U s) • ε := by
  funext V t
  have := frame_ne hs hx hε
  rw [smul_app, ev_eq hs hx hε V t, ev_eq hs hx hε' V t]
  field_simp

theorem ev_smul {ε : SectionEvaluation₂ 𝓛} {c : ℂ} (hε : IsEv x 𝓛 ε) (hc : c ≠ 0) : IsEv x 𝓛 (c • ε) where
  add V s t := by rw [smul_app, smul_app, smul_app, hε.add, mul_add]
  smul V a s := by rw [smul_app, smul_app, hε.smul, mul_left_comm]
  res V W h s hW := by rw [smul_app, smul_app, hε.res V W h s hW]
  ne h0 := by
    apply hε.ne
    funext V t
    have : c * ε V t = 0 := congrFun (congrFun h0 V) t
    exact (mul_eq_zero.1 this).resolve_left hc

theorem app_res (j : 𝓛 ⟶ 𝓜) (h : W ≤ U) (s : Γ(𝓛, U)) :
    j.app W (𝓛.presheaf.map (homOfLE h).op s) = 𝓜.presheaf.map (homOfLE h).op (j.app U s) := by
  have := (j.mapPresheaf).naturality (homOfLE h).op
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(𝓛, U) → Γ(𝓜, W))) this) s

theorem ev_iso (j : 𝓛 ≅ 𝓜) {ε : SectionEvaluation₂ 𝓜} (hε : IsEv x 𝓜 ε) : IsEv x 𝓛 (homEv j.hom ε) where
  add V s t := by simp only [homEv, map_add, hε.add]
  smul V a s := by simp only [homEv, Scheme.Modules.Hom.app_smul, hε.smul]
  res V W h s hW := by simp only [homEv]; rw [app_res, hε.res V W h _ hW]
  ne h0 := by
    apply hε.ne
    funext V t
    have h1 : ε V (j.hom.app V (j.inv.app V t)) = 0 := congrFun (congrFun h0 V) (j.inv.app V t)
    have h2 : j.hom.app V (j.inv.app V t) = t := by
      change (j.inv.app V ≫ j.hom.app V) t = t
      rw [← Scheme.Modules.Hom.comp_app, j.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
    rw [h2] at h1
    exact h1

variable {D : Set (E g)} {e : E g → CPt A}

theorem triv_of {τ : E g → SectionEvaluation₂ 𝓛} (hD : IsOpen D) (he : Hol e) (hτ : ∀ v ∈ D, IsEv (e v) 𝓛 (τ v))
    (h : ∀ v ∈ D, ∃ (U : A.Opens) (s : Γ(𝓛, U)), IsFrameOn s U ∧ In (e v) U ∧ DifferentiableAt ℂ (fun w => τ w U s) v) :
    TrivOn D e 𝓛 τ := by
  refine ⟨hτ, fun V t v hv => ?_⟩
  obtain ⟨U, s, hs, hU, hd⟩ := h v hv.1
  obtain ⟨ho, hc⟩ := he (V ⊓ U) (coef hs V t)
  have hn := ho.mem_nhds (x := v) (in_inf hv.2 hU)
  have h1 : DifferentiableAt ℂ (fun w => val (e w) (V ⊓ U) (coef hs V t) * τ w U s) v :=
    (hc.differentiableAt hn).mul hd
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hn, hD.mem_nhds hv.1] with w hw hwD
  exact ev_eq hs (in_mono inf_le_right hw) (hτ w hwD) V t

theorem ratio {τ τ' : E g → SectionEvaluation₂ 𝓛} (hL : IsInvertible 𝓛) (hD : IsOpen D) (he : Hol e) (hτ : TrivOn D e 𝓛 τ)
    (hτ' : TrivOn D e 𝓛 τ') : ∃ b : E g → ℂ, DifferentiableOn ℂ b D ∧ ∀ v ∈ D, b v ≠ 0 ∧ τ' v = b v • τ v := by
  choose U s hs hU using fun v => exists_frame (e v) hL
  have hb : ∀ v ∈ D, τ' v = (τ' v (U v) (s v) / τ v (U v) (s v)) • τ v := fun v hv =>
    eq_smul (hs v) (hU v) (hτ.isEv v hv) (hτ'.isEv v hv)
  refine ⟨fun v => τ' v (U v) (s v) / τ v (U v) (s v), fun v hv => ?_, fun v hv => ⟨div_ne_zero
    (frame_ne (hs v) (hU v) (hτ'.isEv v hv)) (frame_ne (hs v) (hU v) (hτ.isEv v hv)), hb v hv⟩⟩
  have hn : D ∩ {w | In (e w) (U v)} ∈ 𝓝 v := (hD.inter (he (U v) 0).1).mem_nhds ⟨hv, hU v⟩
  have h1 : DifferentiableAt ℂ (fun w => τ' w (U v) (s v) * (τ w (U v) (s v))⁻¹) v :=
    ((hτ'.diff _ _).differentiableAt hn).mul
      (((hτ.diff _ _).differentiableAt hn).inv (frame_ne (hs v) (hU v) (hτ.isEv v hv)))
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hn] with w hw
  have h2 : τ' w (U v) (s v) = τ' w (U w) (s w) / τ w (U w) (s w) * τ w (U v) (s v) :=
    congrFun (congrFun (hb w hw.1) (U v)) (s v)
  rw [h2, mul_inv_cancel_right₀ (frame_ne (hs v) hw.2 (hτ.isEv w hw.1))]

end Line

theorem line : StLine where
  exists_frame := Line.exists_frame
  exists_ev := Line.exists_ev
  frame_ne := Line.frame_ne
  eq_smul := Line.eq_smul
  smul := Line.ev_smul
  iso j _ _ h := Line.ev_iso j h
  triv_of := Line.triv_of
  ratio := Line.ratio
  triv_smul hτ hb h0 := ⟨fun v hv => Line.ev_smul (hτ.isEv v hv) (h0 v hv),
    fun U s => (hb.mono Set.inter_subset_left).mul (hτ.diff U s)⟩
  triv_iso j _ _ _ hτ := ⟨fun v hv => Line.ev_iso j (hτ.isEv v hv), fun U s => hτ.diff U (j.hom.app U s)⟩
  triv_comp hτ ha := ⟨fun v hv => hτ.isEv _ hv,
    fun U s => (hτ.diff U s).comp ha.differentiableOn fun _ hv => hv⟩
  hol_comp he ha U s := ⟨(he U s).1.preimage ha.continuous, (he U s).2.comp ha.differentiableOn fun _ hv => hv⟩

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
