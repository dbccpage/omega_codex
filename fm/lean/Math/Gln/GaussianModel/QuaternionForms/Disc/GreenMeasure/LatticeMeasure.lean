import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.QuotientLattice
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.Theorems

noncomputable section
namespace QuaternionForms.Green
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F E D R : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] (e : Const F →ᵣ 𝒪 E)

abbrev Ext := RTensor₂ e (𝒪.ofConst F)

abbrev inl : 𝒪 E →ᵣ Ext e := RTensor₂.inl _ _
abbrev inr : 𝒪 F →ᵣ Ext e := RTensor₂.inr _ _

theorem hasConst_ext : HasConst (Ext e) :=
  have : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩
  (RTensor₂.serves_inl e (VField.serves F)).hasConst

theorem exists_action (T : SeriesSpace F) :
    ∃ ρ : Act (Ext e) (𝒪 E)⟦X⟧, ρ 1 = 1 ∧ (∀ᶠ c in far, ρ (inl e c) = C c) ∧ ∀ᶠ a in far, ρ (inr e a) = T.actOver e a := by
  obtain ⟨ρ, -, o, l, r⟩ := RTensor₂.exists_act e (𝒪.ofConst F) (Series.constHom Unit (𝒪 E)).toAct (T.actOver e)
    (Act.agrees_of_apart T.frame fun a p => by simp [T.actOver_apply, T.const p]; rfl) (Apart.commutes NHom.toAct_apart) apart_unit apart_unit
  exact ⟨ρ, by simpa using o, (far_apart ρ).mono fun c p => l.apply_hom p NHom.toAct_apart.symm,
    ((far_apart ρ).and (far_apart _)).mono fun a p => r.apply_hom p.1 p.2⟩

def action (T : SeriesSpace F) : Act (Ext e) (𝒪 E)⟦X⟧ := (exists_action e T).choose

variable {e} (T : SeriesSpace F) (S : Scaling F D) {x y : Point e}

instance : (action e T).Unital := ⟨(exists_action e T).choose_spec.1⟩
theorem action_inl : ∀ᶠ c in far, action e T (inl e c) = C c := (exists_action e T).choose_spec.2.1
theorem action_inr : ∀ᶠ a in far, action e T (inr e a) = T.actOver e a := (exists_action e T).choose_spec.2.2

def ev (x : Point e) : Ext e →ᵣ 𝒪 E := RTensor₂.lift (.id _) x.hom (by simp)

def snd (y : Point e) : Pair F →ᵣ Ext e := Point.pair ⟨inr e, by simp⟩ (y.map (inl e))

@[simp] theorem ev_inl (c) : ev x (inl e c) = c := RTensor₂.lift_inl ..
@[simp] theorem ev_inr (a) : ev x (inr e a) = x a := RTensor₂.lift_inr ..
@[simp] theorem snd_base (c) : snd y (ConfigurationRing.base F _ c) = inl e (e c) := ConfigurationRing.lift_base ..
@[simp] theorem snd_fst (a) : snd y (ConfigurationRing.var F 0 a) = inr e a := ConfigurationRing.lift_var ..
@[simp] theorem snd_snd (a) : snd y (ConfigurationRing.var F 1 a) = inl e (y a) := ConfigurationRing.lift_var ..
@[simp] theorem ev_comp_snd : (ev x).comp (snd y) = x.pair y := ConfigurationRing.hom_ext (by simp) (by simp)
@[simp] theorem ev_snd (a) : ev x (snd y a) = x.pair y a := DFunLike.congr_fun ev_comp_snd a

theorem far_pair (Q : Subring (Pair F)) (h : ∀ᶠ a in far, ConfigurationRing.var F 0 a ∈ Q) (k : ∀ᶠ a in far, ConfigurationRing.var F 1 a ∈ Q) : ∀ᶠ a in far, a ∈ Q :=
  far_induction _ _ (fun Q h k => RTensor.mem (c := fun _ : Fin 2 => 𝒪.ofConst F)
    (fun a => ((ConfigurationRing.var F (0 : Fin 2)).const a).subst (motive := (· ∈ Q)) (h _)) (Fin.forall_fin_two.2 ⟨h, k⟩)) Q h k

theorem action_snd (y : Point e) : ∀ᶠ a in far, action e T (snd y a) = y.hom.series (T.pair a) := by
  refine far_pair (((action e T).toRingHom.comp (snd y).toRingHom).eqLocus (y.hom.series.toRingHom.comp T.pair.toRingHom)) ?_ ?_
  · filter_upwards [action_inr (e := e) T, far_apart (T.frames 0)] with a h p
    simp [h, T.pair_fst p, T.actOver_apply]
  · filter_upwards [far_hom (action_inl (e := e) T) y.hom, far_apart (T.frames 0)] with a h p
    simp [h, T.pair_snd p]

theorem continuous_ev (d : x.depth ≠ 0) : Continuous fun σ => (ev (S.move σ x)).pt := Pt.continuous_iff.2 fun s a => by
  let Q : Subring (Ext e) := ⟨⟨⟨⟨{a | Continuous fun σ => ev (S.move σ x) a}, fun h k => by simpa using h.fun_mul k⟩, by simp [continuous_const]⟩,
    fun h k => by simpa using Continuous.fun_add h k, by simp [continuous_const]⟩, fun h => by simpa using Continuous.fun_neg h⟩
  have : Continuous fun σ => ev (S.move σ x) a := RTensor₂.mem (Q := Q) (by simp [Q, continuous_const])
    (fun a => by simpa [Q] using (x.hom.continuous_depth d).comp' (S.continuous_int.comp' (.prodMk_left a))) a
  exact (𝒪.continuous_lenTo s).comp this

theorem continuous_pair (d : x.depth ≠ 0) (y : Point e) : Continuous fun σ => ((S.move σ x).pair y).pt := by
  simpa using (Pt.continuous_comap (snd y)).comp' (continuous_ev S d)

theorem eq_ev {p : Pt (Ext e)} (h : p ∈ Pt.above (inl e)) {σ} (k : p.comap (snd x) = ((S.move σ x).pair x).pt) : p = (ev (S.move σ x)).pt := by
  have : p.hom = (p.hom.comp (inl e)).comp (ev (S.move σ x)) := RTensor₂.hom_ext (fun c => congrArg (p.hom.comp (inl e)) (ev_inl c).symm) fun a => by
    have : (p.comap (snd x)).hom (ConfigurationRing.var F 0 a) = (p.comap (snd x)).hom (ConfigurationRing.var F 1 (S.int σ a)) := by rw [k]; simp
    change p.hom (inr e a) = p.hom (inl e (ev _ (inr e a))); simpa using this
  rw [← p.pt_hom, this, ← Pt.comap_pt, ← Pt.comap_eq, show p.comap _ = _ from h]; rfl

theorem ev_injective : Injective fun x : Point e => (ev x).pt := fun x y (h : (ev x).pt = (ev y).pt) => Point.ext fun a => by
  have : (ev x).pt.hom (inr e a) = (ev x).pt.hom (inl e (y a)) := by rw [h]; simp
  simpa using this

theorem eq_map_ev (d : x.depth ≠ 0) (t : x.depth ≠ ∞) {ν : Measure (Pt (Ext e))} {μ : Measure D} (h : ∀ᵐ p ∂ν, p ∈ Pt.above (inl e))
    (k : ν.map (Pt.comap (snd x)) = μ.map fun σ => ((S.move σ x).pair x).pt) : ν = μ.map fun σ => (ev (S.move σ x)).pt := by
  have i := (continuous_pair S d x).measurableEmbedding fun σ τ h => S.move_injective t <| ev_injective <|
    eq_ev S (Pt.pt_mem_above.2 ⟨.id E, by ext; simp⟩) (by simpa using h)
  obtain ⟨g, m, c⟩ := i.exists_measurable_extend (continuous_ev S d).measurable fun _ => ⟨(ev x).pt⟩
  rw [← c, ← Measure.map_map m i.measurable, ← k, Measure.map_map m (by fun_prop)]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [h, ae_of_ae_map (Pt.measurable_comap _).aemeasurable (k.symm ▸ (i.ae_map_iff (p := (· ∈ range _))).2 (ae_of_all μ mem_range_self))] with p h ⟨σ, k⟩
  rw [comp_apply, ← k]; exact (eq_ev S h k.symm).trans (congrFun c σ).symm

variable [VComplete F] {S} (Δ : PreDisc S) {P : Profile D} {m : ℕ}

omit [VComplete F] in
theorem pair_move {c : Const F →ᵣ R} (x : Point c) (σ a) : (S.move σ x).pair x a = x ((S.move σ (.id F)).pair (.id F) a) := by
  rw [← NHom.comp_apply]; congr 1; exact ConfigurationRing.hom_ext (by simp) (by simp)

theorem exists_generator (P) {c : Const F →ᵣ R} (x : Point c) : ∃ f, Lies (range (Δ.frames 0)) f ∧ Δ.ker P x = img f :=
  let ⟨f, _, _, _, l, k, _⟩ := (Δ.isKernel P).exists_division
  ⟨_, x.hom.series.lies (lies_prod.1 l).1, by rw [PreDisc.ker, ← k, RIdeal.push_img]⟩

theorem C_mem_stab {c : Const F →ᵣ R} (x : Point c) {a : R} (h : a ⫫ Δ.frame) : C a ∈ RIdeal.stab (Δ.ker P x) := by
  obtain ⟨f, -, k⟩ := exists_generator Δ P x
  have := (Δ.lies_ker (P := P) x).of_frame (Series.C_apart₁ h)
  exact k ▸ mem_stab_of_apart (k ▸ this).symm

theorem measure_pair {τ J} (h : Jets (κ := Fin (m + 1)) Δ.pair (Δ.K P) τ J) :
    τ.measure = ((m + 1 : ℝ≥0∞)⁻¹ • P.measure).map fun σ => ((S.move σ (.id F)).pair (.id F)).pt := by
  have c := (continuous_pair S (x := .id F) (by simp [Point.depth]) (.id F)).measurable
  have := (Δ.isKernel P).regular_measure
  obtain ⟨z, s⟩ := h.scalar (ConfigurationRing.var F 1).hom ((far_apart _).mono fun _ => Δ.pair_snd)
  obtain ⟨w, l⟩ := h.len_eq.and (far_apart Δ.frames)
  refine Act.measure_eq_of_len ?_ (Act.ae_mem_above (ι := (ConfigurationRing.var F 1).hom) s) ?_ w fun a p => ?_
  · rw [Measure.map_smul, ← Δ.measure_K]; exacts [.smul (by simp), c.aemeasurable]
  · refine (ae_map_iff c.aemeasurable (Pt.isClosed_above _).measurableSet).2 (.of_forall fun σ => Pt.pt_mem_above.2 ⟨.id F, ?_⟩)
    ext; simp
  rw [lintegral_map (by fun_prop) c, lintegral_smul_measure]
  simp [← Δ.len_eq P (l a p).2, (l a p).1, ENNReal.inv_mul_cancel_left]

theorem exists_basis (P) : ∃ (m : ℕ) (p : Fin (m + 1) → Const F) (b : Fin (m + 1) → (Const F)⟦X⟧), Lies (range (Δ.frames 0)) (p, b) ∧
    ∀ (E : Type) [VField E] [VComplete E] (e : Const F →ᵣ 𝒪 E) (x : Point e), x.depth ≠ 0 →
      IsBasisMod C (Δ.ker P x) (fun i => e (p i)) fun i => e.series (b i) := by
  obtain ⟨f, m, p, b, l, k, -, h⟩ := (Δ.isKernel P).exists_division
  refine ⟨m, Fin.cons 0 p, Fin.cons 0 b, l.of (by simp +contextual [funext_iff, Fin.forall_fin_succ]), fun E _ _ e x d => ?_⟩
  rw [PreDisc.ker, ← k, RIdeal.push_img]
  convert basis_cons (h E e x d).toIsBasisMod using 1 <;> exact funext (Fin.cases (by simp) (by simp))

theorem exists_lattice [VComplete E] (P) (d : x.depth ≠ 0) (t : x.depth ≠ ∞) : ∃ m τ J, Jets (κ := Fin (m + 1)) (action e Δ.toSeriesSpace) (Δ.ker P x) τ J ∧
    τ.measure = ((m + 1 : ℝ≥0∞)⁻¹ • P.measure).map fun σ => (ev (S.move σ x)).pt := by
  obtain ⟨m, p, b, -, B⟩ := exists_basis Δ P
  obtain ⟨u, U, a⟩ := exists_units (Const F) m (action e Δ.toSeriesSpace, Δ.pair, Δ.frame, p, b)
  have k {E : Type} [VField E] {e : Const F →ᵣ 𝒪 E} (x : Point e) : (Δ.ker P x, fun i => e (p i), fun i => e.series (b i)) ⫫ u :=
    ((Δ.lies_ker x).of_frame (by apart!)).symm.prod (a.symm.of (by simp +contextual [funext_iff, ← map_smul]))
  have hu {E : Type} [VField E] (e : Const F →ᵣ 𝒪 E) (g : 𝔖) : g • u = u → (g • fun i j => e (u i j)) = fun i j => e (u i j) := by
    simp +contextual [funext_iff, ← map_smul]
  have B₀ := B F _ (.id F) (by simp [Point.depth])
  obtain ⟨τ₀, o₀, h₀⟩ := exists_jets B₀ (U.map (𝒪.ofConst F)) Δ.pair
    (far_pair ((RIdeal.stab _).comap Δ.pair.toRingHom)
      ((far_apart Δ.frames).mono fun a p => by simpa [Δ.pair_fst (p.symm.apply 0).symm] using Δ.actOver_mem_stab (.id F) (Δ.apart_frame p))
      ((far_apart Δ.frames).mono fun a p => by simpa [Δ.pair_snd (p.symm.apply 0).symm] using C_mem_stab Δ (.id F) (Δ.apart_frame p)))
    ((Apart.prod (by apart!) (k _)).symm.of (hu _)).symm
  obtain ⟨τ, o, h⟩ := exists_jets (B E e x d) (U.map e) (action e Δ.toSeriesSpace)
    (far_induction (inl e) (inr e) (fun _ => RTensor₂.mem) ((RIdeal.stab _).comap (action e _).toRingHom)
      (((far_apart Δ.frame).and (action_inl (e := e) Δ.toSeriesSpace)).mono fun a p => by simpa [p.2] using C_mem_stab Δ x p.1)
      (((far_apart Δ.frame).and (action_inr (e := e) Δ.toSeriesSpace)).mono fun a p => by simpa [p.2] using Δ.actOver_mem_stab x p.1))
    ((Apart.prod (by apart!) (k _)).symm.of (hu _)).symm
  obtain ⟨z, s⟩ := h.scalar (inl e) (action_inl _)
  refine ⟨m, τ, _, h, eq_map_ev S d t (Act.ae_mem_above s) ?_⟩
  have j f l : jet (B E e x d) (fun i j => e (u i j)) (x.hom.series f) l = x (jet B₀ (fun i j => 𝒪.ofConst F (u i j)) f l) := by
    have := B₀.rem_map (B E e x d) x.hom.toRingHom x.hom.series.toRingHom (by simp) (fun f m => RIdeal.mem_push (φ := x.hom.series) (by simpa using m))
      (by simp) (by simp) f
    simp_all [jet_apply]
  obtain ⟨f, one, w⟩ := h₀.exists_vector
  obtain ⟨z, c⟩ : ∀ᶠ a in far, x.hom.toAct.comp τ₀ a = τ (snd x a) := by
    filter_upwards [w, far_hom h.act (snd x), action_snd Δ.toSeriesSpace x] with a w h k
    have := h (x.hom.series f) 0
    rwa [k, ← map_mul, j, j, w, one, show x (τ₀ 1) = τ 1 by simp [o, o₀], Act.apply_mul_one] at this
  have pos := ENNReal.toReal_pos d t
  have dep := (ENNReal.ofReal_toReal t).symm
  rw [← Act.measure_eq_map c, Act.measure_rescale pos (x.hom.rks_depth dep pos), measure_pair Δ (P := P) ⟨by simpa using h₀.eq_zero, h₀.onto, h₀.act⟩,
    Measure.map_map (Pt.continuous_scale pos).measurable (continuous_pair S (by simp [Point.depth]) _).measurable]
  congr 1; ext σ s a
  rw [comp_apply, Pt.lenTo_scale pos, NHom.lenTo_pt, ← x.hom.lenTo_depth dep pos, ← pair_move]; rfl

end QuaternionForms.Green
