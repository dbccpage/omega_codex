import Gln.GaussianModel.AllRanks.ShtukaField.ReflectionExchange
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Main
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand Grand.Mirror GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Grand.Descent Filter Topology Far 𝔸 Matrix MeasureTheory HaarGroup
open Grand.Sht (flow act)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

theorem exists_flow_mirror (m m' : Mirror (matrices L) n) :
    ∃ d, ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι), m X = m' (flow _ n d X) := by
  obtain ⟨Ω, _, _, P, _, _, _, _, Φ, _, -, f, -⟩ := Curve.IsLine.exists_functionField m.symm.isGeneric.line m.symm.isGeneric.isFull_line 0
  obtain ⟨Ω', _, _, P', _, _, _, _, Φ', _, -, f', -⟩ := Curve.IsLine.exists_functionField m'.symm.isGeneric.line m'.symm.isGeneric.isFull_line 0
  have h : IsOver Φ.ext Φ.var := ⟨Φ.const_eq, fun _ m => Φ.frames_eq ▸ Set.mem_image_of_mem _ m, Φ.rational⟩
  have h' : IsOver Φ'.ext Φ'.var := ⟨Φ'.const_eq, fun _ m => Φ'.frames_eq ▸ Set.mem_image_of_mem _ m, Φ'.rational⟩
  obtain ⟨e, u, S, R, b, r, no⟩ := exists_value (matrices L) n
  obtain ⟨κ, M, B⟩ := exists_bounds e
  obtain ⟨A, vote, -⟩ := exists_isTwistFormulaFamilyVote m.isGeneric m.hasLang h Φ.world b r B
  obtain ⟨A', vote', -⟩ := exists_isTwistFormulaFamilyVote m'.isGeneric m'.hasLang h' Φ'.world b r B
  obtain ⟨D, c, -⟩ := vote.exists_areCoordinates f (h.rational 0) (fun _ => h.const _) (not_const vote no)
  obtain ⟨D', c', -⟩ := vote'.exists_areCoordinates f' (h'.rational 0) (fun _ => h'.const _) (not_const vote' no)
  let q : FarGroup n ≃ₜ* FarGroup n := .refl _
  have far : farAt (FarGroup n) (Φ'.ext.pt 0) = (farAt _ (Φ.ext.pt 0)).comap q := by
    rw [farAt_eq_cocompact Φ.curve, farAt_eq_cocompact Φ'.curve]; exact q.toHomeomorph.comap_cocompact.symm
  obtain ⟨t, p, -, takes⟩ := (Theorem.out c).symmetry q f' far c'
  have scale : (Level.ofEquiv q t p).scale = t := by
    rw [scale_ofEquiv_eq]
    refine mul_right_eq_self₀.2 (.inl ?_)
    have := scale_actLevel (1 : GL (Fin n) 𝔸)
    rw [map_one] at this
    refine Eq.trans ?_ this
    congr 2; ext1 g; simp [q, shiftEquiv, 𝔸.mulEquiv]
  refine ⟨t.log, fun X => ?_⟩
  rw [← m'.isGeneric.emb.eq_iff, m'.emb_apply, ← Sht.act_one X]
  nth_rw 1 [Sht.act_one]
  refine m'.symm.isGeneric.eq_emb_flow_act (σ := m'.isGeneric.emb.comp m.emb) (one_mem _) (by ext : 1; simp) (fun U mem => ?_) X
  rw [Real.exp_log p, map_one, mul_one]
  obtain z | z := le_or_gt U.width 0
  · obtain ⟨U', k, w, -⟩ := m'.symm.isGeneric.line.exists_frame (t * U.width) Set.countable_empty
    have bot {k : Lin} [Tensor k] (U : Frame k (FarGroup n) (Fin n → 𝔸)) (z : U.width ≤ 0) E : U.K E = ⊥ :=
      rk_eq_zero.1 (by simp [U.rk_K, z.trans E.mass_nonneg])
    exact ⟨U', k, w, by simp [bot U z, bot U' (w ▸ mul_nonpos_of_nonneg_of_nonpos p.le z)]⟩
  have k := m.symm.isGeneric.map_mem mem
  have width : (Φ.ext.frame (U.map m.symm.isGeneric.emb)).width = U.width := congrArg (·.width) (Φ.ext.restrict_frame k)
  obtain ⟨T, i, w, -, -, K⟩ := takes _ (Φ.ext.mem k) (width ▸ z) (fun ψ => m (U.K (ψ.about 0))) (by simp [Φ.ext.K_about k, emb_apply])
  obtain ⟨U', i, w', -, -, K'⟩ := exists_frame_below m'.symm.isGeneric.isFull_line Φ'.ext (x := 0) i
    ((Level.surjective_ofEquiv q t p).forall.2 fun ψ => K ψ ▸ Φ'.ext.emb.range_self _)
  refine ⟨U', i, by rw [w', w, width, scale], fun E => Φ'.ext.emb.eq_iff.1 ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Profile (FarGroup n), ψ.about 0 = E := ⟨E, DFunLike.ext _ _ fun x => (about_shift ..).trans (congrArg E (sub_zero x))⟩
  refine Eq.trans (congrArg _ (congrArg _ (DFunLike.ext _ _ fun x => ?_))) ((K' _ 0).trans (K ψ))
  simp [p.le, q]

theorem mirror_unique (m m' : Mirror (matrices L) n) (X : (Sht (matrices L) n).Sub ι) : m X = m' X := by
  obtain ⟨d, e⟩ := exists_flow_mirror m m'
  obtain ⟨Z, z, b, ne⟩ : ∃ Z : L.Sub Unit, intField L Z ∧ Bdl Z ∧ ht Z ≠ 0 := by
    obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
    have b := ((thetaCode L).ht_le.choose_spec s).1
    exact ⟨(thetaCode L).A s, ((Integers.fieldOf_le (A := (thetaCode L).A)).1 le_rfl).2 s, b, fun h =>
      ne (by rw [← (closedFlow L).neutral (t - s) ⟨b, h⟩, ClosedFlow.theta, add_sub_cancel])⟩
  have z' := intField_le_legField L n (intField_frob z d)
  have z := intField_le_legField L n z
  have h := e (Sht.leg₁ L n Z)
  rw [m.map_leg₁ z, Sht.flow_leg₁ z, m'.map_leg₁ z', (Sht.leg₂ L n).eq_iff z z'] at h
  have k := (bdl_frob_and_ht_frob_eq (legField_le_closure L n z) b d).2
  rw [← h, eq_comm, mul_eq_right₀ ne, Real.exp_eq_one_iff] at k
  rw [e, k, Sht.flow_zero]

variable (L n) in
def mirror : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n) := (Classical.arbitrary (Mirror (matrices L) n)).emb

variable (X : (Sht (matrices L) n).Sub ι)

theorem mirror_eq (m : Mirror (matrices L) n) : m X = mirror L n X := mirror_unique ..

@[simp] theorem mirror_mirror : mirror L n (mirror L n X) = X := by
  obtain ⟨m⟩ : Nonempty (Mirror (matrices L) n) := inferInstance
  rw [← mirror_eq _ m, ← mirror_eq _ m.symm, apply_symm_apply]

@[simp] theorem mirror_const (C : (Const L).Sub ι) : mirror L n (Sht.const _ n C) = Sht.const _ n C := Mirror.map_const ..
theorem mirror_flow (ξ : ℝ) : mirror L n (flow _ n ξ X) = flow _ n ξ (mirror L n X) := Mirror.map_flow ..

theorem mirror_act {g} (lin : g ∈ linearGL n) : mirror L n (act _ g X) = flow _ n (absDet g).log (act _ (inverseTransposeOverField g) (mirror L n X)) := by
  have : act _ g (mirror L n (mirror L n X)) = mirror L n _ := Mirror.act_apply _ _ lin
  rw [mirror_mirror] at this; rw [this, mirror_mirror]

theorem mirror_leg₁ {Z : L.Sub ι} (z : legField L n Z) : mirror L n (Sht.leg₁ L n Z) = Sht.leg₂ L n Z := Mirror.map_leg₁ _ z
theorem mirror_leg₂ {Z : L.Sub ι} (z : legField L n Z) : mirror L n (Sht.leg₂ L n Z) = Sht.leg₁ L n Z := Mirror.map_leg₂ _ z

end FormsAsCovers.Blur.Contact
