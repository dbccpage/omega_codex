import Gln.GaussianModel.MaassForms.Curve.Hom.Jets
import Gln.GaussianModel.MaassForms.Curve.Extension

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] {G G' G'' : HaarGroup} {P P' P'' : Type} [MulAction G P] [MulAction G' P']
  [MulAction G'' P''] [Points G P] [Points G' P'] [Points G'' P''] {ι : Type} [Finite ι]

structure HaarGroup.Level (G G' : HaarGroup) where
  dom : OpenSubgroup G'
  proj : G' → G
  map_mul {g h} : g ∈ dom → h ∈ dom → proj (g * h) = proj g * proj h
  continuousOn : ContinuousOn proj dom
  surjective (g) : ∃ g' ∈ dom, proj g' = g
  isCompact : IsCompact {g | g ∈ dom ∧ proj g = 1}
  thickness : ℝ
  pos : 0 < thickness

namespace HaarGroup.Level

@[simps] def ofEquiv (e : G' ≃ₜ* G) (t : ℝ) (p : 0 < t) : G.Level G' :=
  ⟨⊤, e, fun _ _ => _root_.map_mul e _ _, (map_continuous e).continuousOn, fun g => ⟨e.symm g, by simp⟩, by simp, t, p⟩

variable (G) in
@[simps!] def refl : G.Level G := ofEquiv (.refl G) 1 one_pos

variable (l : G.Level G') (l' : G'.Level G'')

def hom : l.dom.toSubgroup →* G := .mk' (l.proj ·) fun g h => l.map_mul g.2 h.2

theorem continuous_hom : Continuous l.hom := l.continuousOn.comp_continuous continuous_subtype_val (·.2)
theorem surjective_hom : Surjective l.hom := fun g => let ⟨u, m, e⟩ := l.surjective g; ⟨⟨u, m⟩, e⟩
@[simp] theorem proj_one : l.proj 1 = 1 := l.hom.map_one
theorem proj_inv {g} (m : g ∈ l.dom) : l.proj g⁻¹ = (l.proj g)⁻¹ := l.hom.map_inv ⟨g, m⟩

theorem isCompact_iff {K : Set G} : IsCompact (l.hom ⁻¹' K) ↔ IsCompact {g | g ∈ l.dom ∧ l.proj g ∈ K} :=
  Subtype.isCompact_iff.trans (.of_eq (congrArg _ (Subtype.image_preimage_coe (l.dom : Set G') (l.proj ⁻¹' K))))

theorem isCompact_preimage {K : Set G} (c : IsCompact K) : IsCompact {g | g ∈ l.dom ∧ l.proj g ∈ K} :=
  l.isCompact_iff.1 (Morphisms.isCompact_preimage _ l.continuous_hom l.surjective_hom (l.isCompact_iff.2 l.isCompact) c)

theorem eventually_mem {V : Set G'} (o : IsOpen V) (h : {g | g ∈ l.dom ∧ l.proj g = 1} ⊆ V) : ∀ᶠ u in 𝓝 1, ∀ g ∈ l.dom, l.proj g = u → g ∈ V := by
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (1 : G)
  have := (((l.isCompact_preimage c).diff o).image_of_continuousOn (l.continuousOn.mono fun _ m => m.1.1)).isClosed
  filter_upwards [n, this.compl_mem_nhds (x := 1) fun ⟨g, m, e⟩ => m.2 (h ⟨m.1.1, e⟩)] with u k a g m e
  exact by_contra fun b => a ⟨g, ⟨⟨m, e ▸ k⟩, b⟩, e⟩

@[simps proj thickness] def trans : G.Level G'' where
  dom := {
    carrier := {g | g ∈ l'.dom ∧ l'.proj g ∈ l.dom}
    mul_mem' a b := ⟨mul_mem a.1 b.1, l'.map_mul a.1 b.1 ▸ mul_mem a.2 b.2⟩
    one_mem' := by simp
    inv_mem' a := ⟨inv_mem a.1, l'.proj_inv a.1 ▸ inv_mem a.2⟩
    isOpen' := l'.continuousOn.isOpen_inter_preimage l'.dom.isOpen l.dom.isOpen }
  proj := l.proj ∘ l'.proj
  map_mul a b := (congrArg _ (l'.map_mul a.1 b.1)).trans (l.map_mul a.2 b.2)
  continuousOn := l.continuousOn.comp_inter l'.continuousOn
  surjective g := by
    obtain ⟨g, m, rfl⟩ := l.surjective g
    obtain ⟨g, n, rfl⟩ := l'.surjective g
    exact ⟨g, ⟨n, m⟩, rfl⟩
  isCompact := (congrArg IsCompact (Set.ext fun _ => and_assoc)).mpr (l'.isCompact_preimage l.isCompact)
  thickness := l.thickness * l'.thickness
  pos := mul_pos l.pos l'.pos

@[simp] theorem mem_trans_dom {g} : g ∈ (l.trans l').dom ↔ g ∈ l'.dom ∧ l'.proj g ∈ l.dom := .rfl

def profile (ψ : Profile G) : Profile G' := .ofFun ((l.dom : Set G').indicator fun g => l.thickness * ψ (l.proj g))
  (Set.indicator_nonneg fun _ _ => mul_nonneg l.pos.le (ψ.nonneg _))
  (continuous_indicator (by simp [l.dom.isClopen]) (l.dom.isClosed.closure_eq.symm ▸ (ψ.continuous.comp_continuousOn l.continuousOn).const_mul _))
  (.of_support_subset_isCompact (l.isCompact_preimage ψ.hasCompactSupport) fun _ h =>
    (Set.indicator_apply_ne_zero.1 h).imp_right fun n => subset_tsupport ψ (right_ne_zero_of_mul n))

@[irreducible] def scale : ℝ := ⨆ ψ, (l.profile ψ).mass / ψ.mass

theorem profile_apply (ψ g) : l.profile ψ g = (l.dom : Set G').indicator (fun g => l.thickness * ψ (l.proj g)) g := rfl
theorem profile_of_mem (ψ) {g} (m : g ∈ l.dom) : l.profile ψ g = l.thickness * ψ (l.proj g) := by simp [profile_apply, m]
theorem profile_pos {ψ g} : 0 < l.profile ψ g ↔ g ∈ l.dom ∧ 0 < ψ (l.proj g) := by by_cases m : g ∈ l.dom <;> simp [profile_apply, m, l.pos]

theorem scale_spec : 0 < l.scale ∧ ∀ ψ, (l.profile ψ).mass = l.scale * ψ.mass := by
  obtain ⟨r, p, h⟩ := Morphisms.exists_integral _ l.continuous_hom l.surjective_hom (l.isCompact_iff.2 l.isCompact)
  have q := mul_pos p l.pos
  have e (ψ) : (l.profile ψ).mass = r * l.thickness * ψ.mass := by
    simp only [Divisor.mass_eq_integral, profile_apply]
    rw [MeasureTheory.integral_indicator l.dom.isOpen.measurableSet, ← MeasureTheory.integral_subtype_comap l.dom.isOpen.measurableSet, mul_assoc,
      ← MeasureTheory.integral_const_mul]
    exact h (l.thickness * ψ ·) (by fun_prop)
  obtain ⟨ψ, o⟩ := exists_profile_mass G zero_le_one
  have : l.scale = r * l.thickness := by
    unfold scale
    exact IsGreatest.csSup_eq ⟨⟨ψ, by simp [e, o]⟩, Set.forall_mem_range.2 fun φ => div_le_of_le_mul₀ (by simp) q.le (e φ).le⟩
  exact this ▸ ⟨q, e⟩

theorem scale_pos : 0 < l.scale := l.scale_spec.1
@[simp] theorem mass_profile (ψ) : (l.profile ψ).mass = l.scale * ψ.mass := l.scale_spec.2 ψ
theorem scale_eq {r} (h : ∀ ψ, (l.profile ψ).mass = r * ψ.mass) : l.scale = r :=
  (exists_profile_mass G zero_le_one).elim fun ψ e => by simpa [e] using h ψ
theorem integral_sq (ψ) : ∫ g, l.profile ψ g ^ 2 = l.thickness * l.scale * ∫ g, ψ g ^ 2 := by
  have (g : G') : l.profile ψ g ^ 2 = l.thickness * l.profile (ψ.weigh ψ 1) g := by by_cases m : g ∈ l.dom <;> simp [profile_apply, m]; ring
  simp only [this, MeasureTheory.integral_const_mul, ← Divisor.mass_eq_integral, mass_profile]
  simp [Divisor.mass_eq_integral, sq, mul_assoc]
@[simp] theorem profile_zero : l.profile 0 = 0 := by ext; simp [profile_apply]
theorem profile_add (ψ φ) : l.profile (ψ + φ) = l.profile ψ + l.profile φ := by ext g; by_cases m : g ∈ l.dom <;> simp [profile_apply, m, mul_add]
theorem profile_smul (c : ℝ) (ψ) : l.profile (c • ψ) = c • l.profile ψ := by ext g; by_cases m : g ∈ l.dom <;> simp [profile_apply, m, mul_left_comm]
@[gcongr] theorem profile_mono {ψ φ} (h : ψ ≤ φ) : l.profile ψ ≤ l.profile φ := (exists_add_of_le h).elim fun _ e => by simp [e, profile_add]
theorem profile_star (ψ : Profile G) : l.profile ψ.star = (l.profile ψ).star := by ext g; by_cases m : g ∈ l.dom <;> simp [profile_apply, m, l.proj_inv]
theorem profile_about (ψ : Profile G) {g} (m : g ∈ l.dom) : l.profile (ψ.about (l.proj g)) = (l.profile ψ).about g := by
  ext u; by_cases n : u ∈ l.dom <;> simp [profile_apply, m, n, mul_mem_cancel_right, l.map_mul, l.proj_inv]
theorem profile_translate (ψ : Profile G) {g} (m : g ∈ l.dom) : l.profile (l.proj g • ψ) = g • l.profile ψ := by
  ext u; by_cases n : u ∈ l.dom <;> simp [profile_apply, m, n, mul_mem_cancel_left, l.map_mul, l.proj_inv]
@[simp] theorem profile_ofEquiv (e : G' ≃ₜ* G) (t p ψ g) : (ofEquiv e t p).profile ψ g = t * ψ (e g) := profile_of_mem _ _ trivial
theorem surjective_profile (d : l.dom = ⊤) (i : Injective l.proj) : Surjective l.profile := fun ψ => by
  have m (g) : g ∈ l.dom := d ▸ trivial
  let e := IsHomeomorph.homeomorph l.hom
    ⟨l.continuous_hom, Morphisms.isOpenMap _ l.continuous_hom l.surjective_hom, i.comp Subtype.val_injective, l.surjective_hom⟩
  let f := e.symm.trans (IsEmbedding.subtypeVal.toHomeomorphOfSurjective fun g => ⟨⟨g, m g⟩, rfl⟩)
  have (g : G') : f (l.proj g) = g := congrArg Subtype.val (e.symm_apply_apply ⟨g, m g⟩)
  exact ⟨l.thickness⁻¹ • .ofFun (ψ ∘ f) (fun _ => ψ.nonneg _) (ψ.continuous.comp f.continuous) (ψ.hasCompactSupport.comp_homeomorph f), by
    ext g; simp [profile_of_mem, m, this, l.pos.le, l.pos.ne']⟩
theorem surjective_ofEquiv (e : G' ≃ₜ* G) (t p) : Surjective (ofEquiv e t p).profile := surjective_profile _ rfl e.injective
theorem surjective_refl : Surjective (refl G).profile := surjective_ofEquiv _ _ _
theorem scale_ofEquiv (e : G' ≃ₜ* G) (t p) (h : MeasureTheory.MeasurePreserving e) : (ofEquiv e t p).scale = t := scale_eq _ fun ψ => by
  simp only [Divisor.mass_eq_integral, profile_ofEquiv, MeasureTheory.integral_const_mul, h.integral_comp e.toHomeomorph.measurableEmbedding]
@[simp] theorem profile_refl (ψ) : (refl G).profile ψ = ψ := by ext; simp [profile_apply]
@[simp] theorem scale_refl : (refl G).scale = 1 := scale_eq _ (by simp)
@[simp] theorem profile_trans (ψ) : (l.trans l').profile ψ = l'.profile (l.profile ψ) := by
  ext g; by_cases m : g ∈ l'.dom <;> by_cases n : l'.proj g ∈ l.dom <;> simp [profile_apply, m, n]; ring
@[simp] theorem scale_trans : (l.trans l').scale = l.scale * l'.scale := scale_eq _ fun ψ => by simp; ring

theorem thin_low {δ : ℝ} (p : 0 < δ) : ∀ᶠ α in thin G, ∀ x y : P', (l.profile α).about x y ≤ δ := by
  obtain ⟨ψ, o⟩ := Morphisms.exists_pos G
  obtain ⟨M, b⟩ := (Divisor.Uniform.about (P := P') (l.profile ψ)).bounded
  obtain ⟨t, q, h⟩ := exists_pos_mul_lt p M
  filter_upwards [thin_le_profile (ψ := t • ψ) (by simp [o, q])] with α a x y
  refine (Divisor.about_mono (l.profile_mono a) x y).trans ?_
  rw [profile_smul, Divisor.about_smul, Divisor.smul_apply, max_eq_left q.le]
  obtain ⟨B, -, b⟩ := b _ ⟨x, rfl⟩
  obtain z | z := le_or_gt ((l.profile ψ).about x y) 0
  exacts [by nlinarith, by nlinarith [(b y z).1]]

theorem thin_share {s : Set (Profile G')} (h : s ∈ thin G') : ∃ c, ∀ᶠ α in thin G, ∃ β ∈ s, β ≤ l.profile α ∧ (l.profile α).mass ≤ c * β.mass := by
  obtain ⟨V, n, δ, p, h⟩ := eventually_thin.1 h
  obtain ⟨χ, one, sub, le⟩ := exists_profile_nhds n
  obtain ⟨W, w, o, m⟩ := eventually_nhds_iff.1 one
  obtain ⟨t, k, cover⟩ := l.isCompact.elim_nhds_subcover (fun k => (k⁻¹ * ·) ⁻¹' W) fun k _ => (o.preimage (continuous_const_mul _)).mem_nhds (by simpa)
  refine ⟨t.card, ?_⟩
  filter_upwards [thin_mass_pos, thin_le (div_pos p l.pos),
    thin_support (l.eventually_mem (isOpen_biUnion fun _ _ => o.preimage (continuous_const_mul _)) cover)] with α pos low near
  let β := (l.profile α).weigh χ 1
  have b : β ≤ l.profile α := fun g => mul_le_of_le_one_right (by simp) (le _)
  have : l.profile α ≤ ∑ k ∈ t, k • β := Divisor.le_def.2 fun g => (le_or_gt (l.profile α g) 0).elim (·.trans (Divisor.nonneg ..)) fun z => by
    obtain ⟨d, z⟩ := l.profile_pos.1 z
    obtain ⟨u, i, j⟩ := Set.mem_iUnion₂.1 (near (subset_tsupport α z.ne') g d rfl)
    rw [Divisor.sum_apply]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Divisor.nonneg ..) i)
    simpa [β, w _ j, (k u i).2] using congrArg (· g) (l.profile_translate α (k u i).1)
  have mass : (l.profile α).mass ≤ t.card * β.mass := by simpa using Divisor.mass_mono this
  refine ⟨β, h β (fun z => (mul_pos l.scale_pos pos).not_ge (by simpa [z] using mass)) (fun g n => sub (by simpa using right_ne_zero_of_mul n))
    fun g => (b g).trans ?_, b, mass⟩
  by_cases m : g ∈ l.dom <;> simp [profile_apply, m, p.le, (le_div_iff₀' l.pos).1 (low _)]

structure Maps (σ : Ω.Sub Unit → Ω'.Sub Unit) (T : Frame Ω G P) (x : P) (T' : Frame Ω' G' P') (x' : P') : Prop where
  width : T'.width = l.scale * T.width
  K (ψ : Profile G) : σ (T.K (ψ.about x)) = T'.K ((l.profile ψ).about x')

namespace Maps

variable {l l'} {f : Ω.Sub Unit → Ω'.Sub Unit} {T : Frame Ω G P} {x : P} {T' : Frame Ω' G' P'} {x' : P'}

theorem K_zero (h : l.Maps f T x T' x') : f (T.K 0) = T'.K 0 := by simpa using h.K 0

protected theorem smul (h : l.Maps f T x T' x') {g} (m : g ∈ l.dom) : l.Maps f T (l.proj g • x) T' (g • x') :=
  ⟨h.1, fun ψ => by rw [← Divisor.about_about, h.K, l.profile_about ψ m, Divisor.about_about]⟩

protected theorem trans {f'} {T'' : Frame Ω'' G'' P''} {x''} (h : l.Maps f T x T' x') (h' : l'.Maps f' T' x' T'' x'') :
    (l.trans l').Maps (f' ∘ f) T x T'' x'' := ⟨by rw [h'.1, h.1, scale_trans]; ring, by simp [h.K, h'.K]⟩

variable {F : SubField Ω} {σ : PartialFieldEmb F Ω'} (h : l.Maps (σ ·) T x T' x') (o : T.Over F x)
include h o

protected theorem move (g) : l.Maps (σ ·) (T.move g) x (T'.move g) x' := ⟨h.1, fun ψ => (σ.map_perm g (o ψ)).trans (congrArg _ (h.K ψ))⟩

theorem unit (p : 0 < T.width) : T.unit = T'.unit * l.scale := by
  have := σ.rk_eq o.K_zero
  rw [show σ (T.K 0) = _ from h.K_zero, T.rk_K, T'.rk_K] at this
  simpa [h.1, p.le, p.ne', (mul_pos l.scale_pos p).le, ← mul_assoc] using this.symm

theorem mark {X : Ω.Sub ι} (m : F X) (ψ : Profile G) : σ (T.mark (ψ.about x) X) = T'.mark ((l.profile ψ).about x') (σ X) := by
  have := o ψ; have := o.K_zero
  simp (disch := in_class) [Frame.mark, ← h.K, ← h.K_zero]

protected theorem disjoint {ψ φ : Profile G} (w : ψ.mass + φ.mass < T.width) (d : Disjoint (ψ.about x) (φ.about x)) :
    Disjoint ((l.profile ψ).about x') ((l.profile φ).about x') := by
  have e := σ.rk_eq (F.inf (o ψ) (o φ))
  rw [σ.map_inf (o ψ) (o φ), show σ _ = _ from h.K ψ, show σ _ = _ from h.K φ, ← T.K_add d, ← T'.K_sup, T.rk_K_of_le (by simpa using w.le), T'.rk_K,
    h.unit o ((add_nonneg (by simp) (by simp)).trans_lt w), mul_assoc, mul_right_inj' T'.unit_pos.ne'] at e
  have a := (le_max_left ..).trans e.le
  have b := Divisor.mass_sup_add_inf ((l.profile ψ).about x') ((l.profile φ).about x')
  simp only [Divisor.mass_add, Divisor.mass_about, mass_profile, h.1] at a b
  exact disjoint_iff.2 (Divisor.mass_eq_zero.1 (le_antisymm (by linarith) (by simp)))

end Maps

end HaarGroup.Level

namespace Curve

structure Hom (C : Curve Ω G P) (C' : Curve Ω' G' P') where
  emb : SitedFieldEmbedding Ω Ω'
  level : G.Level G'
  pt : P → P'
  exists_frame {T} : T ∈ C.frames → ∃ T' ∈ C'.frames, ∀ y, level.Maps (emb ·) T y T' (pt y)

variable {C : Curve Ω G P} {C' : Curve Ω' G' P'} {C'' : Curve Ω'' G'' P''}

@[simps] def Hom.comp (φ' : C'.Hom C'') (φ : C.Hom C') : C.Hom C'' := ⟨φ'.emb.comp φ.emb, φ.level.trans φ'.level, φ'.pt ∘ φ.pt, fun m =>
  let ⟨_, m', h⟩ := φ.exists_frame m; let ⟨T, m'', h'⟩ := φ'.exists_frame m'; ⟨T, m'', fun y => (h y).trans (h' _)⟩⟩

theorem Ext.maps {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} (e : C.Ext C') {T} (m : T ∈ C.frames) (y) :
    (HaarGroup.Level.refl G).Maps (e.emb ·) T y (e.frame T) (e.pt y) := ⟨by simp [e.width_eq m], by simp [e.K_about m]⟩

@[simps] def Ext.hom {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} (e : C.Ext C') : C.Hom C' :=
  ⟨e.emb, .refl G, e.pt, fun m => ⟨_, e.mem m, e.maps m⟩⟩

variable (C) in
theorem exists_hom_smul (g : G) : ∃ φ : C.Hom C, φ.emb = .id Ω ∧ φ.pt = (g • ·) ∧ φ.level.scale = 1 := by
  let e : G ≃ₜ* G := ⟨MulAut.conj g⁻¹, IsTopologicalGroup.continuous_conj _, (continuous_const_mul _).mul continuous_const⟩
  have (u : G) : e u = g⁻¹ * u * g⁻¹⁻¹ := rfl
  have s := HaarGroup.Level.scale_ofEquiv e 1 one_pos ((MeasureTheory.measurePreserving_mul_left _ g⁻¹).mul_right _ _)
  refine ⟨⟨.id Ω, .ofEquiv e 1 one_pos, (g • ·), fun {T} m => ⟨_, C.translate_mem m g⁻¹, fun y => ⟨by simp [s], fun ψ => congrArg T.K ?_⟩⟩⟩, rfl, rfl, s⟩
  rw [← Divisor.about_about, Divisor.translate_about]; congr 1; ext; simp [this, mul_assoc]

namespace Var

structure Hom (v : C.Var) (v' : C'.Var) (l : G.Level G') where
  emb : PartialFieldEmb v.field Ω'
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → v'.const (emb X)
  wide (w : ℝ) : ∃ T ∈ v.frames, ∃ T' ∈ v'.frames, w ≤ T.width ∧ l.Maps (emb ·) T v.pt T' v'.pt

variable [Complete Ω] [Complete Ω'] [IsRich Ω] [IsRich Ω'] {v : C.Var} {v' : C'.Var} {l : G.Level G'} {T : Frame Ω G P} {T' : Frame Ω' G' P'}
  {A : Ω.Sub ι} {y : P} {y' : P'}

namespace Hom

variable (ρ : v.Hom v' l)

theorem exists_frame (A : Ω.Sub ι) (w : ℝ) :
    ∃ T ∈ v.frames, ∃ T' ∈ v'.frames, w ≤ T.width ∧ l.Maps (ρ.emb ·) T v.pt T' v'.pt ∧ On T.sitesᶜ A ∧ On T'.sitesᶜ A := by
  obtain ⟨T, m, T', m', w, h⟩ := ρ.wide w
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨g, d⟩ := Site.exists_disjoint (T.countable.union T'.countable) c
  rw [Set.image_union, Set.disjoint_union_right] at d
  exact ⟨_, Ground.move_mem m g, _, Ground.move_mem m' g, w, h.move (v.field_K m) g, On.compl o d.1.symm, On.compl o d.2.symm⟩

theorem field (a : v.field A) : v'.field (ρ.emb A) :=
  let ⟨_, m, _, m', w, h⟩ := ρ.wide 1
  (Ground.adjoin_le_of_frame (N := ρ.emb.preimage v'.field) m (one_pos.trans_le w) (fun _ _ _ c => ⟨v.const_le c, v'.const_le (ρ.const c)⟩)
    (fun ψ => ⟨v.field_K m ψ, (congrArg (v'.field ·) (h.K ψ)).mpr (v'.field_K m' _)⟩) a).2

theorem val_eq (σ : PartialFieldEmb (v.adjoin y) Ω') (c : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, v.const X → σ X = ρ.emb X) (m : T ∈ v.frames) (m' : T' ∈ v'.frames)
    (p : 0 < T.width) (h : l.Maps (ρ.emb ·) T v.pt T' v'.pt) (h' : l.Maps (σ ·) T y T' y') (a : v.field A) : v'.val y' (ρ.emb A) = σ (v.val y A) :=
  Morphisms.point_eq ((v'.val y').comp ρ.emb.toPPoint fun _ _ _ => ρ.field) σ (fun _ _ _ x => (c x).trans (v'.val_const y' (ρ.const x)).symm) m p
    (fun ψ => (congrArg _ (h.K ψ)).trans ((v'.val_K y' m' _).trans (h'.K ψ).symm)) a

theorem tr_eq {g} (d : g ∈ l.dom) (a : v.field A) : v'.tr g (ρ.emb A) = ρ.emb (v.tr (l.proj g) A) := by
  obtain ⟨T, m, T', m', w, h⟩ := ρ.wide 1
  rw [tr_apply, tr_apply]
  exact ρ.val_eq (y := l.proj g • v.pt) (y' := g • v'.pt) (ρ.emb.restrict (v.adjoin_smul _ v.pt).le) (fun _ _ _ _ => rfl) m m' (by linarith) h (h.smul d) a

theorem follows (m : T ∈ v.frames) (m' : T' ∈ v'.frames) (w : 0 < T.width) (h : l.Maps (ρ.emb ·) T v.pt T' v'.pt) (a : v.field A) (o : On T'.sitesᶜ A)
    {ε : ℝ} (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y ∈ MulAction.orbit G v.pt,
      exc (v'.Γ T' (ρ.emb A)) (ρ.emb (T.mark (α.about y) (v.val y A))) ≤ 2 * ε * T.unit * α.mass := by
  obtain ⟨δ, q, low⟩ := Morphisms.excess_sections_mark_le_of_low_divisor v' (ρ.field a) p
  filter_upwards [l.thin_low (P' := P') q, thin_support (v.dist_val_smul a p)] with α b near
  rintro _ ⟨g, rfl⟩
  obtain ⟨g, d, rfl⟩ := l.surjective g
  rw [← tr_apply, (h.smul d).mark (.smul (v.field_K m) _) (v.field_tr _ a)]
  refine (low T' m' (ρ.emb.toPPoint.on a o) _ _ (b _) (ρ.emb.toPPoint.on (v.field_tr _ a) ((v.val _).on a o)) fun x z => ?_).trans_eq ?_
  · obtain ⟨u, n, rfl⟩ := Divisor.about_pos.1 z
    obtain ⟨d', z⟩ := l.profile_pos.1 n
    rw [smul_smul, ← tr_apply, ρ.tr_eq (mul_mem d' d) a, PartialFieldEmb.toPPoint_apply, ρ.emb.exc_apply_apply (v.field_tr _ a) (v.field_tr _ a), l.map_mul d' d, tr_apply, mul_smul]
    exact (excess_le_dist₂ ..).trans (near (subset_tsupport α z.ne') _)
  · simp [h.unit (v.field_K m) w]; ring

theorem Γ_eq (m : T ∈ v.frames) (m' : T' ∈ v'.frames) (h : l.Maps (ρ.emb ·) T v.pt T' v'.pt) (a : v.dom T A) (o : On T'.sitesᶜ A) :
    v'.Γ T' (ρ.emb A) = ρ.emb (v.Γ T A) := by
  have z := v.const_le m.2.K_zero
  have g := v.const_le (v.const_Γ T A)
  have top : ρ.emb ((T.K 0).pow ι) = (T'.K 0).pow ι := by rw [ρ.emb.map_pow z, ← h.K_zero]
  have le := top ▸ ρ.emb.mono g (v.field.pow z) (v.Γ_le T A)
  obtain w | w := le_or_gt T.width 0
  · have : (T'.K 0).pow ι = ⊥ := by simp [← top, (T.K_eq_bot (E := 0)).2 (by simpa)]
    rw [le_bot_iff.1 (le.trans this.le), le_bot_iff.1 ((v'.Γ_le ..).trans this.le)]
  refine le_antisymm ?_ ?_ <;> refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (by simp))
  · obtain ⟨M, cloud⟩ := v.dist_inf_mark_sections_le m a (half_pos p)
    obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (2 * T.unit * (max M 0 + 1))
    obtain ⟨α, cloud, f, pos, one⟩ := ((cloud (max M 0 + 1)).and ((ρ.follows m m' w h a.1 o q).and
      (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos)))).exists
    obtain ⟨s, orbit, d, mass⟩ := Morphisms.exists_disjoint_finset_orbit v.pt M pos one
    have k (y) (i : y ∈ s) : v.field (T.mark (α.about y) (v.val y A)) := by
      obtain ⟨g, rfl⟩ := orbit i
      rw [← Divisor.about_about]; exact Morphisms.field_mark v m (v.field_tr g a.1) _
    refine (excess_triangle₄ _ (ρ.emb _) _).trans ((add_le_add ?_ ((ρ.emb.exc_apply_apply (v.field.inf (v.field.pow z) (v.field.finsetInf k)) g).trans_le
      ((excess_le_dist₂ ..).trans (cloud s d mass)))).trans_eq (add_halves ε))
    grw [ρ.emb.map_inf (v.field.pow z) (v.field.finsetInf k), top, ρ.emb.map_finsetInf k, Morphisms.excess_inf_finsetInf_le (v'.Γ_le ..),
      s.sum_le_card_nsmul _ _ fun y i => f y (orbit i), nsmul_eq_mul]
    nlinarith [mass.2, mul_pos q T.unit_pos]
  · obtain ⟨η, q, t⟩ := v'.excess_sections_le₂ m' (A := ρ.emb A) ⟨ρ.field a.1, ρ.emb.toPPoint.on a.1 o⟩ p
    obtain ⟨c, share⟩ := l.thin_share t
    obtain ⟨α, ⟨β, t, b, mass⟩, pos, small⟩ := (share.and (thin_mass_pos.and (((v.tendsto_jets_Γ m a).const_mul c).eventually_le_const (u := η) (by simpa)))).exists
    refine t _ (ρ.const (v.const_Γ ..)) le ?_
    have := T'.unit_pos; have := l.scale_pos; have := β.mass_nonneg; have := exc_nonneg (v.Γ T A) (T.mark (α.about v.pt) A)
    grw [← small, mul_right_comm, ← mass, Frame.jets, ← Morphisms.mark_anti (Divisor.about_mono b _), ← h.mark (v.field_K m) a.1,
      ρ.emb.exc_apply_apply g (Morphisms.field_mark v m a.1 _)] <;> rw [Frame.jets, h.unit (v.field_K m) w]
    · rw [l.mass_profile]; exact le_of_eq (by field_simp)
    · positivity

theorem h0_eq (a : v.field A) (w) : v'.h0 (ρ.emb A) (l.scale * w) = l.scale * v.h0 A w := by
  obtain ⟨T, m, T', m', wide, h, o, o'⟩ := ρ.exists_frame A (max w 1)
  rw [max_le_iff] at wide
  obtain ⟨ψ, e⟩ := exists_profile_mass G (sub_nonneg.2 wide.1)
  have g := v.const_le (v.const_Γ T A)
  have k := v.field_K m ψ
  have := ρ.emb.rk_eq (v.field.inf g (v.field.pow k))
  rw [ρ.emb.map_inf g (v.field.pow k), ρ.emb.map_pow k, show ρ.emb (T.K _) = _ from h.K ψ, ← ρ.Γ_eq m m' h ⟨a, o⟩ o', v.rk_Γ_inf m ⟨a, o⟩,
    v'.rk_Γ_inf m' ⟨ρ.field a, ρ.emb.toPPoint.on a o'⟩, h.unit (v.field_K m) (by linarith)] at this
  simpa [e, h.1, ← mul_sub, mul_assoc, T'.unit_pos.ne'] using this

theorem range_eq (a : v.field A) :
    (Set.range fun w => w * rk (ρ.emb A) - v'.h0 (ρ.emb A) w) = .range fun w => l.scale * (w * rk A - v.h0 A w) := by
  rw [← (mul_left_surjective₀ l.scale_pos.ne').range_comp]
  simp only [comp_def, ρ.h0_eq a, ρ.emb.rk_eq a, mul_sub, mul_assoc]

theorem subbundle_emb_iff (a : v.field A) : v'.Subbundle₃ (ρ.emb A) ↔ v.Subbundle₃ A := and_congr (iff_of_true (ρ.field a) a) <| by
  rw [ρ.range_eq a, Set.range_comp' (l.scale * ·)]; exact (OrderIso.mulLeft₀ _ l.scale_pos).bddAbove_image
theorem ht_eq (a : v.field A) : v'.ht (ρ.emb A) = l.scale * v.ht A := by
  unfold ht; rw [Real.mul_iSup_of_nonneg l.scale_pos.le]; exact congrArg sSup (ρ.range_eq a)
theorem const_iff (a : v.field A) : v'.const (ρ.emb A) ↔ v.const A := by simp [Var.const_iff, ρ.subbundle_emb_iff a, ρ.ht_eq a, l.scale_pos.ne']
theorem step_eq (a : v.field A) (w) : v'.step (ρ.emb A) (l.scale * w) = ρ.emb (v.step A w) := by
  have s := v.mem_field_of_bdl (v.subbundle_step a w)
  refine eq_of_le_of_rk_le (v'.step_le_of_h0 (ρ.field a) (ρ.field s) (ρ.emb.mono s a (v.step_le a w)) ?_) ?_
  · rw [ρ.h0_eq a, ρ.h0_eq s, v.h0_eq_step a, v.h0_eq_step s, v.step_step a, min_self]
  refine (ρ.emb.rk_eq s).trans_le (Morphisms.rk_step_le v a fun t => le_of_mul_le_mul_left ?_ l.scale_pos)
  simpa only [← mul_sub, ρ.h0_eq a, mul_assoc] using Morphisms.h0_sub_le v' (ρ.field a) (l.scale * w) (l.scale * t)

theorem field_eq (d : l.dom = ⊤) (i : Injective l.proj) : v'.field = v'.const ⊔ ρ.emb.range := by
  obtain ⟨T, m, T', m', w, h⟩ := ρ.wide 1
  exact le_antisymm (Ground.adjoin_le_of_frame m' (h.1 ▸ mul_pos l.scale_pos (by linarith)) le_sup_left
    ((l.surjective_profile d i).forall.2 fun ψ => SubField.sup_right ⟨_, v.field_K m ψ, h.K ψ⟩)) (sup_le v'.const_le (ρ.emb.range_le.2 fun _ _ _ => ρ.field))

end Hom

variable (v v' l) in
theorem exists_hom (σ : PartialFieldEmb v.const Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, v.const X → v'.const (σ X)) (r : v.Rational y)
    (wide : ∀ w, ∃ T ∈ v.frames, ∃ T' ∈ v'.frames, w ≤ T.width ∧ l.Maps (σ ·) T y T' y') :
    ∃ ρ : v.Hom v' l, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → ρ.emb X = σ X) ∧
      (∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.field A → v'.val y' (ρ.emb A) = σ (v.val y A)) ∧
      ∀ T ∈ v.frames, ∀ T' ∈ v'.frames, l.Maps (σ ·) T y T' y' → l.Maps (ρ.emb ·) T v.pt T' v'.pt := by
  obtain ⟨u, t⟩ := exists_tendsto_far G y
  choose g d e using fun n => l.surjective (u n)
  simp only [← e] at t
  have t' : Tendsto (g · • y') atTop (far G' P') := by
    obtain ⟨ψ, p⟩ := Morphisms.exists_pos G
    obtain ⟨T, m, T', -, w, h⟩ := wide (2 * ψ.mass + 1)
    refine Morphisms.tendsto_far (ψ := l.profile ψ) (by simpa [l.profile_pos]) fun i => (t.eventually (ψ.eventually_disjoint (ψ.about (l.proj (g i) • y)))).mono fun j => ?_
    simp only [← Divisor.about_about, ← l.profile_about ψ (d _)]
    exact h.disjoint (r T m) (by simp; linarith)
  let I := {p : v.frames × v'.frames // l.Maps (σ ·) p.1.1 y p.2.1 y'} × Profile G
  have s : SameType σ (fun p : I => p.1.1.1.1.K (p.2.about v.pt)) fun p => p.1.1.2.1.K ((l.profile p.2).about v'.pt) := .of_pi fun n p i X c => by
    have n (a) := Ground.move_mem (i a).1.1.1.2 (p a)
    have h (a) := (i a).1.2.move (r _ (i a).1.1.1.2) (p a)
    have b (j) := v.const.pi fun a => (r _ (n a)).smul (l.proj (g j)) (i a).2
    have f (j) := (σ.map_pi fun a => (r _ (n a)).smul (l.proj (g j)) (i a).2).trans (congrArg _ (funext fun a => ((h a).smul (d j)).K (i a).2))
    have := tendsto_nhds_unique ((v'.generic _ _ (fun a => l.profile (i a).2) _ (fun a => Ground.move_mem (i a).1.1.2.2 (p a)) (m c)).comp t')
      (((v.generic _ _ (fun a => (i a).2) X n c).comp t).congr fun j => (σ.exc_apply_apply (b j) c).symm.trans (congrArg (exc · _) (f j)))
    have rank := f 0 ▸ σ.rk_eq (b 0)
    simp [excess_eq_rank_sub_rank_inf₂, Frame.block, Frame.rk_K] at this rank
    linarith
  obtain ⟨T, n, T', n', w, h⟩ := wide 1
  have p := one_pos.trans_le w
  let τ : PartialFieldEmb v.field Ω' := s.extend.restrict (Ground.adjoin_le_of_frame n p (SubField.le_adjoin ..) fun ψ =>
    v.const.adjoin_self (fun p : I => p.1.1.1.1.K (p.2.about v.pt)) (⟨(⟨T, n⟩, ⟨T', n'⟩), h⟩, ψ))
  have c {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : v.const X) : τ X = σ X := s.extend_const x
  have maps (T) (n : T ∈ v.frames) (T') (n' : T' ∈ v'.frames) (h : l.Maps (σ ·) T y T' y') : l.Maps (τ ·) T v.pt T' v'.pt :=
    ⟨h.1, fun ψ => s.extend_gen (⟨(⟨T, n⟩, ⟨T', n'⟩), h⟩, ψ)⟩
  let ρ : v.Hom v' l := ⟨τ, fun x => c x ▸ m x, fun w => let ⟨T, n, T', n', w, h⟩ := wide w; ⟨T, n, T', n', w, maps T n T' n' h⟩⟩
  exact ⟨ρ, c, ρ.val_eq (σ.restrict r.adjoin_eq.le) (fun _ _ _ x => (c x).symm) n n' p (maps T n T' n' h) h, maps⟩

variable (v v' l) in
theorem exists_hom_of_surjective (s : Surjective l.profile) (σ : PartialFieldEmb v.const Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, v.const X → v'.const (σ X))
    (r : v.Rational y) (r' : v'.Rational y') (wide : ∀ w, ∃ T ∈ v.frames, ∃ T' ∈ C'.frames, w ≤ T.width ∧ l.Maps (σ ·) T y T' y') :
    ∃ ρ : v.Hom v' l, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → ρ.emb X = σ X) ∧
      (∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.field A → v'.val y' (ρ.emb A) = σ (v.val y A)) ∧
      ∀ T ∈ v.frames, ∀ T' ∈ C'.frames, l.Maps (σ ·) T y T' y' → T' ∈ v'.frames ∧ l.Maps (ρ.emb ·) T v.pt T' v'.pt := by
  have mem {T T'} (n : T ∈ v.frames) (n' : T' ∈ C'.frames) (h : l.Maps (σ ·) T y T' y') : T' ∈ v'.frames :=
    (Ground.mem_frames_iff r').2 ⟨n', s.forall.2 fun ψ => h.K ψ ▸ m (r T n ψ)⟩
  obtain ⟨ρ, c, val, maps⟩ := exists_hom v v' l σ m r fun w => let ⟨T, n, T', n', w, h⟩ := wide w; ⟨T, n, T', mem n n' h, w, h⟩
  exact ⟨ρ, c, val, fun T n T' n' h => ⟨mem n n' h, maps T n T' (mem n n' h) h⟩⟩

section

variable {u : C.Var} (le : v.Le u.toGround) (e : u.pt = v.pt)
include le e

def Hom.ofLe : v.Hom u (.refl G) := ⟨(SitedFieldEmbedding.id Ω).toPartialFieldEmb _, fun c => le.const c, fun w =>
  let ⟨T, m, w, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, T, le.frames ⟨m, o⟩, w, by simp, by simp [e]⟩⟩

@[simp] theorem Hom.ofLe_apply : (Hom.ofLe le e).emb A = A := rfl
theorem field_le_of_le : v.field ≤ u.field := fun _ _ _ => (Hom.ofLe le e).field
theorem h0_of_le (a : v.field A) : u.h0 A = v.h0 A := funext (by simpa using (Hom.ofLe le e).h0_eq a)
theorem bdl_iff_bdl_of_field (a : v.field A) : u.Subbundle₃ A ↔ v.Subbundle₃ A := (Hom.ofLe le e).subbundle_emb_iff a
theorem ht_of_le (a : v.field A) : u.ht A = v.ht A := by simpa using (Hom.ofLe le e).ht_eq a
theorem step_of_le (a : v.field A) : u.step A = v.step A := funext (by simpa using (Hom.ofLe le e).step_eq a)
theorem Γ_of_le (m : T ∈ v.frames) (a : v.dom T A) : u.Γ T A = v.Γ T A := (Hom.ofLe le e).Γ_eq m (le.frames m) ⟨by simp, by simp [e]⟩ a a.2
theorem val_of_le (a : v.field A) (y) : u.val y A = v.val y A :=
  let ⟨_, m, w, o⟩ := v.wide 1
  (Hom.ofLe le e).val_eq (y := y) (.refl _) (fun _ _ _ _ => rfl) ⟨m, o⟩ (le.frames ⟨m, o⟩) (by linarith) ⟨by simp, by simp [e]⟩ ⟨by simp, by simp⟩ a

end

initialize_simps_projections Var (+toGround, -const, -base)

variable (v) in
@[simps toGround pt] def moveTo (h : v.Generic y) : C.Var := ⟨v.toGround, y, h⟩

variable (v) in
@[simps] def Hom.moveTo (h : v.Generic y) : v.Hom (v.moveTo h) (.refl G) := ⟨v.emb h, fun c => by rwa [emb_apply, v.val_const y c], fun w =>
  let ⟨T, m, w, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, T, ⟨m, o⟩, w, by simp, by simp [v.val_K y ⟨m, o⟩]⟩⟩

end Var

theorem Ext.generic_pt [Complete Ω] [Complete Ω'] [IsRich Ω] [IsRich Ω'] {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} (e : C.Ext C')
    (v : C.Var) : (e.ground v.toGround).Generic (e.pt v.pt) := by
  obtain ⟨L, _, _, _, R, _, _, D, f, u, -, -, eq, -⟩ := C'.exists_var (e.pt v.base)
  have le : (v.const.image e.emb).image f.emb ≤ .image f.emb ⊤ := (SubField.gc _).monotone_l le_top
  let u' : D.Var := ⟨f.ground (e.ground v.toGround), u.pt, u.generic.anti (eq ▸ ⟨le, fun T m => ⟨m.1, fun ψ => le (m.2 ψ)⟩⟩)⟩
  let j := f.comp e
  have mem {T} (m : T ∈ v.frames) : j.frame T ∈ u'.frames := f.frame_mem (e.frame_mem m)
  obtain ⟨ρ, c, -, maps⟩ := v.exists_hom u' (.refl G) (j.emb.toPartialFieldEmb _) (fun _ _ X x => ⟨_, ⟨X, x, rfl⟩, rfl⟩) v.rational_base fun w =>
    let ⟨T, m, w, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, _, mem ⟨m, o⟩, w, j.maps m v.base⟩
  have onto : u'.field ≤ ρ.emb.range := (ρ.field_eq rfl injective_id).trans_le (sup_le (by
    rintro _ _ _ ⟨_, ⟨X, x, rfl⟩, rfl⟩; exact ⟨X, v.const_le x, c x⟩) le_rfl)
  have : u'.Generic (j.pt v.pt) := u'.generic_iff.2 fun ι _ A B x y => by
    obtain ⟨T, m, w, -⟩ := v.exists_frame 1 Set.countable_empty
    have val {A : Ω.Sub ι} := ρ.val_eq (A := A) (j.emb.toPartialFieldEmb _) (fun _ _ _ x => (c x).symm) m (mem m) (by linarith)
      (maps T m _ (mem m) (j.maps m.1 _)) (j.maps m.1 v.pt)
    obtain ⟨⟨A, a, rfl⟩, B, b, rfl⟩ := And.intro (onto x) (onto y)
    simp [val a, val b, v.val_pt, a, b]
  intro ι _ T ψ X m x
  have block (y) : Frame.block (f.frame <| T ·) ψ (f.pt y) = f.emb (Frame.block T ψ y) := by simp [Frame.block, f.K_about (m _).1]
  simpa [comp_def, j, block] using (this ι _ ψ (f.emb X) (fun i => f.frame_mem (m i)) ⟨X, x, rfl⟩).comp (tendsto_far_of_injective f.pt f.injective)

@[simps toGround pt] def Ext.var [Complete Ω] [Complete Ω'] [IsRich Ω] [IsRich Ω'] {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} (e : C.Ext C')
    (v : C.Var) : C'.Var := ⟨e.ground v.toGround, e.pt v.pt, e.generic_pt v⟩

@[simps] def Ext.varHom [Complete Ω] [Complete Ω'] [IsRich Ω] [IsRich Ω'] {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} (e : C.Ext C')
    (v : C.Var) : v.Hom (e.var v) (.refl G) := ⟨e.emb.toPartialFieldEmb _, fun x => ⟨_, x, rfl⟩, fun w =>
  let ⟨T, m, w, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, _, e.frame_mem ⟨m, o⟩, w, e.maps m _⟩⟩

end Curve

end Maass
