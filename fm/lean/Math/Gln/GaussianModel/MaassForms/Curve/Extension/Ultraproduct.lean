import Gln.GaussianModel.MaassForms.Curve.Extension.PointUltrapower
import Gln.GaussianModel.MaassForms.Curve.Extension.Subframes
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function GenericPoints

variable {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] [Points G P] [Points G P'] {I : Type} {𝒰 : Ultrafilter I}
  (Λ : Points.Ultra G P P' 𝒰) {K : I → Lin} [∀ i, Tensor (K i)]

namespace Points.Ultra

structure Lim (T : ∀ i, Frame (K i) G P) (T' : Frame (FieldUltraproduct 𝒰 K) G P') : Prop where
  width : Tendsto (fun i => (T i).width) 𝒰 (𝓝 T'.width)
  unit : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 T'.unit)
  sites : T'.sites = ⋃ i, (T i).sites
  K_sum {n} (ψ : Fin n → Profile G) (x : Fin n → I → P) : T'.K (∑ a, (ψ a).about (Λ.lim (x a))) = ulim 𝒰 fun i => (T i).K (∑ a, (ψ a).about (x a i))
  K_about (ψ : Profile G) (x) : T'.K (ψ.about (Λ.lim x)) = ulim 𝒰 fun i => (T i).K (ψ.about (x i))

variable {T U : ∀ i, Frame (K i) G P} {T' U' : Frame (FieldUltraproduct 𝒰 K) G P'} {E A : I → Divisor G P} {E' : Divisor G P'}

theorem hasLim_K (c : (⋃ i, (T i).sites).Countable) (E : I → Divisor G P) : HasLim fun i => (T i).K (E i) :=
  .of_on c fun i => On.mono ((T i).on_K _) (Set.subset_iUnion (fun i => (T i).sites) i)

variable {Λ} in
theorem Lifts.ultralimit_eq_of_lifts {u} (c : (⋃ i, (T i).sites).Countable) (hu : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 u)) (e : Λ.Lifts E E') (a : Λ.Lifts A E') :
    ulim 𝒰 (fun i => (T i).K (E i)) = ulim 𝒰 fun i => (T i).K (A i) := by
  have := hasLim_K c
  have {E A} (e : Λ.Lifts E E') (a : Λ.Lifts A E') : ulim 𝒰 (fun i => (T i).K (E i)) ≤ ulim 𝒰 fun i => (T i).K (A i) :=
    ultralimit_le_iff.2 (squeeze_zero (fun _ => exc_nonneg ..) (fun i => (T i).excess_kernel_le ..) (by simpa using hu.mul (a.sub e).mass))
  exact (this e a).antisymm (this a e)

theorem exists_lim {w u : ℝ} (c : (⋃ i, (T i).sites).Countable) (hw : Tendsto (fun i => (T i).width) 𝒰 (𝓝 w))
    (hu : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 u)) (p : 0 < u) : ∃ T', Λ.Lim T T' := by
  have := hasLim_K c
  choose L l _ using Λ.exists_lifts
  refine ⟨⟨fun E => ulim 𝒰 fun i => (T i).K (L E i), w, u, _, p, c, fun E => ?_, fun E => rk_ultralimit_eq ?_, fun E A => ?_⟩, hw, hu, rfl,
    fun ψ x => (l _).ultralimit_eq_of_lifts c hu (Λ.lifts_sum _ fun _ => Λ.lifts_about _ _), fun ψ x => (l _).ultralimit_eq_of_lifts c hu (Λ.lifts_about _ _)⟩
  · exact on_ultralimit (.of_forall fun i => On.mono ((T i).on_K _) (Set.subset_iUnion (fun i => (T i).sites) i))
  · simpa only [Frame.rk_K] using hu.mul ((hw.sub (l E).mass).max tendsto_const_nhds)
  · simp [(l _).ultralimit_eq_of_lifts c hu ((l E).sup (l A)), Frame.K_sup]

namespace Lim

variable {Λ} (t : Λ.Lim T T') (u : Λ.Lim U U')

theorem of_lifts (w : Tendsto (fun i => (T i).width) 𝒰 (𝓝 T'.width)) (u : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 T'.unit))
    (s : T'.sites = ⋃ i, (T i).sites) (h : ∀ E E', Λ.Lifts E E' → T'.K E' = ulim 𝒰 fun i => (T i).K (E i)) : Λ.Lim T T' :=
  ⟨w, u, s, fun _ _ => h _ _ (Λ.lifts_sum _ fun _ => Λ.lifts_about _ _), fun _ _ => h _ _ (Λ.lifts_about _ _)⟩

include t

theorem hasLim (E : I → Divisor G P) : HasLim fun i => (T i).K (E i) := hasLim_K (t.sites ▸ T'.countable) E
theorem sites_subset (i) : (T i).sites ⊆ T'.sites := t.sites ▸ Set.subset_iUnion (fun i => (T i).sites) i

theorem K_eq (e : Λ.Lifts E E') : T'.K E' = ulim 𝒰 fun i => (T i).K (E i) := by
  obtain ⟨n, ψ, x, rfl⟩ := Λ.exists_sum E'
  exact (t.K_sum ψ x).trans ((Λ.lifts_sum _ fun _ => Λ.lifts_about _ _).ultralimit_eq_of_lifts (t.sites ▸ T'.countable) t.unit e)

theorem unique (u : Λ.Lim T U') : T' = U' :=
  Frame.ext (funext fun E => let ⟨_, e, _⟩ := Λ.exists_lifts E; (t.K_eq e).trans (u.K_eq e).symm) (tendsto_nhds_unique t.width u.width)
    (tendsto_nhds_unique t.unit u.unit) (t.sites.trans u.sites.symm)

theorem sub (e : Λ.Lifts E E') : Λ.Lim (fun i => (T i).sub (E i)) (T'.sub E') :=
  .of_lifts (t.width.sub e.mass) t.unit t.sites fun _ _ a => t.K_eq (e.add a)

theorem translate (g) : Λ.Lim (fun i => (T i).translate g) (T'.translate g) := .of_lifts t.width t.unit t.sites fun _ _ a => t.K_eq (a.translate g)

theorem move (g) : Λ.Lim (fun i => (T i).move g) (T'.move g) :=
  have := t.hasLim; .of_lifts t.width t.unit (by simp [t.sites, Set.image_iUnion]) fun _ _ a => by simp [t.K_eq a]

end Lim

variable {Λ} {ψ : Profile G} {δ : ℝ} {A' : Divisor G P'}

theorem Lifts.isBox (e : Λ.Lifts E E') (a : Λ.Lifts A A') (h : IsBox ψ E' A') (d : 0 < δ) : ∀ᶠ i in 𝒰, IsBox ψ ((E i).lower δ) ((A i).lower δ) := by
  have := Points.nonempty G (P := P)
  refine GenericPoints.eventually_forall fun y => GenericPoints.eventually_forall fun x => ?_
  filter_upwards [(e.tendsto y).eventually_lt_const (lt_add_of_pos_right _ (half_pos d)),
    (a.tendsto x).eventually_lt_const (lt_add_of_pos_right _ (half_pos d)), ((Λ.lifts_about ψ x).tendsto y).eventually_const_lt (sub_lt_self _ d)] with i p q r
  have := h (Λ.lim y) (Λ.lim x)
  simp only [Divisor.lower_apply]; grind

theorem Lifts.lower_le (a : Λ.Lifts A A') (e : Λ.Lifts E E') (h : A' ≤ E') (d : 0 < δ) : ∀ᶠ i in 𝒰, (A i).lower δ ≤ E i := by
  have := Points.nonempty G (P := P)
  simp only [Divisor.le_def] at h ⊢
  refine GenericPoints.eventually_forall fun x => ?_
  filter_upwards [((a.tendsto x).sub (e.tendsto x)).eventually_lt_const ((sub_nonpos.2 (h _)).trans_lt d)] with i p
  exact max_le (by linarith [le_max_left δ 0]) (by simp)

theorem Lifts.margin (a : Λ.Lifts A A') (e : Λ.Lifts E E') (h : ∀ u x, 0 < ψ u → 0 < A' x → ψ u + A' x ≤ min (E' (u • x)) (E' x)) (d : 0 < δ) :
    ∀ᶠ i in 𝒰, ∀ u x, 0 < ψ u → 0 < (A i).lower δ x → ψ u + (A i).lower δ x ≤ min (E i (u • x)) (E i x) := by
  have := Points.nonempty G (P := P)
  refine GenericPoints.eventually_forall fun u => GenericPoints.eventually_forall fun x => Ultrafilter.eventually_imp.2 fun p => ?_
  obtain ⟨g, -, t⟩ := exists_limit ψ.hasCompactSupport (p.mono fun _ p => subset_tsupport ψ p.ne')
  have near := ((a.tendsto x).sub ((e.tendsto fun i => u i • x i).min (e.tendsto x))).add
    ((((E'.continuous_orbit (Λ.lim x)).tendsto g).comp t).min (tendsto_const_nhds (x := E' (Λ.lim x))))
  rw [Λ.lim_smul_of_tendsto t, sub_add_cancel] at near
  filter_upwards [near.eventually_lt_const (lt_add_of_pos_right _ d), (a.tendsto x).eventually_lt_const (lt_add_of_pos_right _ d), p] with i q r p
  have := h (u i) (Λ.lim x) p
  simp only [Divisor.lower_apply, max_eq_left d.le, lt_max_iff, lt_irrefl, or_false, comp_apply] at q ⊢
  intro l; rw [max_eq_left l.le]; linarith [this (by linarith)]

theorem Lim.rules (t : Λ.Lim T T') (u : Λ.Lim U U') {c V} {D : ∀ i, (K i).Sub Unit} [HasLim D]
    (h : ∀ᶠ i in 𝒰, Frame.Rules c V (T i) (U i) ψ (D i)) : Frame.Rules c V T' U' ψ (ulim 𝒰 D) := by
  have := t.hasLim; have := u.hasLim
  refine ⟨fun {E' A'} box => ?_, ?_, fun {E' A'} s l l' le m => ?_⟩
  · obtain ⟨E, e, -⟩ := Λ.exists_lifts E'; obtain ⟨A, a, -⟩ := Λ.exists_lifts A'
    have : Tendsto (fun δ => T'.box U' (E'.lower δ) (A'.lower δ)) (𝓝 0) (𝓝 (T'.box U' E' A')) :=
      ((T'.tendsto_K_lower E').inf_nhds tendsto_const_nhds).sup_nhds (tendsto_const_nhds.inf_nhds (U'.tendsto_K_lower A'))
    refine ge_of_tendsto (x := 𝓝[>] 0) (this.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ d => ?_)
    simp only [Frame.box, t.K_eq Λ.lifts_zero, u.K_eq Λ.lifts_zero, t.K_eq (e.lower δ), u.K_eq (a.lower δ), ← ultralimit_inf, ← ultralimit_sup]
    exact ultralimit_mono₄ ((h.and (e.isBox a box d)).mono fun _ h => h.1.le_box h.2)
  · rw [t.K_eq Λ.lifts_zero, u.K_eq Λ.lifts_zero, ← ultralimit_inf]
    exact le_of_tendsto_of_tendsto (tendsto_exc_ultralimit ..) ((t.unit.mul u.unit).mul (((t.width.add u.width).const_mul _).add_const _))
      (h.mono fun _ h => h.exc_le)
  obtain ⟨E, e, -⟩ := Λ.exists_lifts E'; obtain ⟨A, a, -⟩ := Λ.exists_lifts A'
  refine ge_of_tendsto (x := 𝓝[>] 0) (((((A'.tendsto_mass_lower.const_sub _).const_mul _).add_const _).const_mul _).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun δ d => ?_)
  simp only [Frame.box, t.K_eq Λ.lifts_zero, u.K_eq Λ.lifts_zero, t.K_eq e, u.K_eq e, ← ultralimit_inf, ← ultralimit_sup]
  refine le_of_tendsto_of_tendsto (tendsto_exc_ultralimit ..)
    ((t.unit.mul u.unit).mul ((((t.width.add u.width).sub (a.lower δ).mass).const_mul _).add_const _)) ?_
  filter_upwards [h, e.mass.eventually_lt t.width l, e.mass.eventually_lt u.width l', a.lower_le e le d, a.margin e m d] with i h using h.excess_box_le s

theorem Lim.obeys (t : Λ.Lim T T') (u : Λ.Lim U U') {c V} {D : ∀ i, (K i).Sub Unit} [HasLim D] (h : ∀ i, Obeys c V (T i) (U i) ψ (D i)) :
    Obeys c V T' U' ψ (ulim 𝒰 D) := fun E' A' l l' => by
  obtain ⟨E, e, -⟩ := Λ.exists_lifts E'; obtain ⟨A, a, -⟩ := Λ.exists_lifts A'
  refine (t.sub e).rules (u.sub a) ?_
  filter_upwards [e.mass.eventually_lt t.width l, a.mass.eventually_lt u.width l'] with i using h i _ _

theorem Lim.compatible (t : Λ.Lim T T') (u : Λ.Lim U U') {c V} (h : ∀ i, (T i).Compatible c V (U i)) : T'.Compatible c V U' := fun ψ => by
  obtain ⟨R, r, room⟩ := exists_room (T'.countable.union U'.countable)
  choose D h using fun i => h i ψ
  choose g fix o using fun i => room (D i)
  have := HasLim.of_on r o
  exact ⟨_, t.obeys u (D := fun i => perm (g i) (D i)) fun i => (obeys_emb (perm (g i))
    (fun E => (On.fixed ((T i).on_K E) fun s m => fix i s (.inl (t.sites_subset i m))).symm)
    (fun E => (On.fixed ((U i).on_K E) fun s m => fix i s (.inr (u.sites_subset i m))).symm) (by simp)).2 (h i)⟩

end Points.Ultra

theorem Curve.exists_uprod (C : ∀ i, Curve (K i) G P) {c V} (b : ∀ i, (C i).bound = c ∧ (C i).nhd = V)
    (wide : ∃ᶠ w in atTop, ∃ (T : ∀ i, Frame (K i) G P) (u : ℝ), (⋃ i, (T i).sites).Countable ∧ ∀ i, T i ∈ (C i).frames ∧ (T i).width = w ∧ (T i).unit = u) :
    ∃ C' : Curve (FieldUltraproduct 𝒰 K) G P', C'.bound = c ∧ C'.nhd = V ∧ C'.frames = {T' | ∃ T : ∀ i, Frame (K i) G P, (∀ i, T i ∈ (C i).frames) ∧ Λ.Lim T T'} := by
  obtain ⟨i⟩ := nonempty_of_neBot (𝒰 : Filter I)
  refine ⟨⟨{T' | ∃ T : ∀ i, Frame (K i) G P, (∀ i, T i ∈ (C i).frames) ∧ Λ.Lim T T'}, c, V,
    (b i).1 ▸ (C i).bound_nonneg, (b i).2 ▸ (C i).nhd_mem, fun w => ?_, fun ⟨T, m, t⟩ E => ?_,
    fun ⟨T, m, t⟩ g => ⟨_, fun i => (C i).translate_mem (m i) g, t.translate g⟩, fun ⟨T, m, t⟩ g => ⟨_, fun i => (C i).move_mem (m i) g, t.move g⟩,
    fun ⟨T, m, t⟩ ⟨U, n, u⟩ d => ?_⟩, rfl, rfl, rfl⟩
  · obtain ⟨w, l, T, u, c, h⟩ := wide.forall_exists_of_atTop w
    have e : Tendsto (fun i => (T i).width) 𝒰 (𝓝 w) := by simp [h]
    obtain ⟨T', t⟩ := Λ.exists_lim (u := u) c e (by simp [h]) ((h i).2.2 ▸ (T i).unit_pos)
    exact ⟨T', ⟨T, fun i => (h i).1, t⟩, l.trans (tendsto_nhds_unique e t.width).le⟩
  · obtain ⟨E, e, -⟩ := Λ.exists_lifts E
    exact ⟨_, fun i => (C i).sub_mem (m i) _, t.sub e⟩
  · exact t.compatible u fun i => (b i).1 ▸ (b i).2 ▸ (C i).compatible (m i) (n i) (d.mono (t.sites_subset i) (u.sites_subset i))

end Maass
