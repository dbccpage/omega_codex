import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.GenericReduction
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.SimultaneousTranslates
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.Embedding
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.TubeTranslates

noncomputable section
namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Var Surface.Ground.Tiny
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {V : Set 𝔾} {b : ℝ}

def value (y : CMPoint) (X : 𝓜.Fn.Sub Unit) : K.Sub Unit := down 𝓜 ((𝓜.v.exists_isValue (𝓜.cm y)).choose X)

variable {𝓜}

theorem value_const (y) {X} (c : 𝓜.v.const X) : value 𝓜 y X = down 𝓜 X := by rw [value, (𝓜.v.exists_isValue _).choose_spec.2.1 X c]

theorem value_K (y) {T ψ} (m : T ∈ 𝓜.v.frames) (f : 𝓜.S.Fits T ψ) (g : 𝔾) : value 𝓜 y (T.K (g • 𝓜.v.pt) ψ) = down 𝓜 (T.K (𝓜.cm (g • y)) ψ) := by
  rw [value, (𝓜.v.exists_isValue _).choose_spec.2.2 T m g ψ f, map_smul]

theorem value_tiny (y) (p : 𝓜.v.Tiny V b) (g : 𝔾) : value 𝓜 y (p.T.K (g • 𝓜.v.pt) p.ψ) = kernel p (g • y) := value_K y p.mem p.fits g

variable (𝓜) in
theorem isValue (y) : 𝓜.v.IsValue (value 𝓜 y) := by
  obtain ⟨h, c, k⟩ := (𝓜.v.exists_isValue (𝓜.cm y)).choose_spec
  replace h := h.congr (y := fun X => 𝓜.const (value 𝓜 y X)) fun X r => const_down <| by
    obtain r | ⟨T, m, g, ψ, f, rfl⟩ := r
    · rwa [c X r]
    · rw [k T m g ψ f]; exact (𝓜.rational y).smul g T m ψ
  exact ⟨fun r => by simpa using h.rk_eq r, fun g r => 𝓜.const.eq_iff.1 (by simpa using h.map_perm g r),
    fun r => by simpa only [← Hom.map_finsetSup, 𝓜.const.rk_eq] using h.rk_sup_le r⟩

variable (𝓜) in
theorem eventually_isPair (t) : ∀ᶠ P in sound K, ∀ y y', 𝓜.v.IsPair t (fun X => P.emb (value 𝓜 y X)) fun X => P.emb (value 𝓜 y' X) := by
  have k (X Y : K.Sub Unit) := (((((tendsto_sound.1 tendsto_id).sup (X := X) (X' := Y) (.self trivial) (.self trivial)).tendsto_rk.const_sub
    (rk (X ⊔ Y))).const_mul (t.2 : ℝ))).eventually_le_const (u := 1) (by simp)
  filter_upwards [(eventually_all_finset t.1).2 fun X _ => (eventually_all_finset t.1).2 fun Y _ => k (down 𝓜 X) (down 𝓜 Y)] with P k y y'
  refine ⟨(isValue 𝓜 y).point P.emb.toPoint, (isValue 𝓜 y').point P.emb.toPoint, fun c => by simp only [value_const _ c], fun X m Y n c d => ?_⟩
  simp only [value_const _ c, value_const _ d]
  rw [← (down 𝓜).rk_eq (𝓜.v.const.sup c d), (down 𝓜).map_sup c d]; exact k X m Y n

variable {I : Type} (𝒰 : Ultrafilter I) (P : I → Val K) {y y' : I → CMPoint}

instance (p : 𝓜.v.Tiny V b) : HasLim fun i => kernel p (y i) :=
  .of_on p.T.countable fun _ => (down 𝓜).toPPoint.on (𝓜.rational _ _ p.mem _) (p.T.on_K ..)

def limit (y : I → CMPoint) (p : 𝓜.v.Tiny V b) := ulim 𝒰 fun i => (P i).toPoint (kernel p (y i))

variable {𝒰 P}

theorem limit_eq_iff {p : 𝓜.v.Tiny V b} : limit 𝒰 P y p = limit 𝒰 P y' p ↔
    Tendsto (fun i => dist ((P i).toPoint (kernel p (y i))) ((P i).toPoint (kernel p (y' i)))) 𝒰 (𝓝 0) := ultralimit_eq_iff ..

theorem limit_smul {γ : I → 𝔾} {g} (t : Tendsto γ 𝒰 (𝓝 g)) (y : I → CMPoint) (p : 𝓜.v.Tiny V b) :
    limit 𝒰 P (fun i => γ i • y i) p = limit 𝒰 P (g • y ·) p := by
  have l y (g h : 𝔾) : dist (kernel p (g • y)) (kernel p (h • y)) ≤ dist (p.T.K (g • 𝓜.v.pt) p.ψ) (p.T.K (h • 𝓜.v.pt) p.ψ) :=
    value_tiny y p g ▸ value_tiny y p h ▸ (isValue 𝓜 y).dist_le (regular_K_smul p.mem p.fits g) (regular_K_smul p.mem p.fits h)
  rw [limit_eq_iff]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ((P i).toPoint.dist_le _ _).trans (l (y i) (γ i) g)) ?_
  simpa only [Function.comp_apply] using! tendsto_iff_dist_tendsto_zero.1 (((p.T.continuous_K_smul 𝓜.v.pt p.ψ).tendsto g).comp t)

theorem tendsto_limit {n} (p : Fin n → 𝓜.v.Tiny V b) (y : I → CMPoint) (X) :
    Tendsto (fun i => rk ((P i).toPoint (kernels p (y i)) ⊓ (P i).toPoint X)) 𝒰
      (𝓝 (rk (Lin.Sub.pi (fun a => limit 𝒰 P y (p a)) ⊓ ulim 𝒰 fun i => (P i).toPoint X))) := by
  simpa [kernels, limit] using tendsto_rk_ultralimit 𝒰 fun i => Lin.Sub.pi (fun a => (P i).toPoint (kernel (p a) (y i))) ⊓ (P i).toPoint X

variable (𝓜) in
include 𝓜 in
theorem sound_of_unit (h : ∀ (X Y : K.Sub Unit), ∀ ε > 0, ∀ᶠ i in 𝒰, rk (X ⊔ Y) ≤ rk ((P i).red X ⊔ (P i).red Y) + ε) : Tendsto P 𝒰 (sound K) := by
  have : IsRich K := ⟨.of_image 𝓜.const (by rw [← SitedFieldEmbedding.range, ← 𝓜.const_eq]; exact 𝓜.v.rich)⟩
  let j := (Galois.Point.ulim 𝒰 fun i => (P i).toPoint).toSitedFieldEmbedding fun _ _ => keeps_of_unit fun X Y => le_of_forall_pos_le_add fun ε e => by
    simpa using ge_of_tendsto ((tendsto_rk_ultralimit 𝒰 fun i => (P i).toPoint X ⊔ (P i).toPoint Y).add_const ε) (h X Y ε e)
  refine tendsto_sound.2 fun ι _ X Y _ _ => ?_
  rw [← j.rk_eq, j.map_inf]
  simpa [j] using tendsto_rk_ultralimit 𝒰 fun i => (P i).toPoint X ⊓ (P i).toPoint Y

variable (s : Tendsto P 𝒰 (sound K))
include s

theorem exists_general {H} (h : 𝓜.v.DenseOrbits H) (V b) (y : I → CMPoint) : ∃ l : Filter 𝔾, l.NeBot ∧ ∀ w : 𝔾 → I → CMPoint,
    (∀ g (p : 𝓜.v.Tiny V b), limit 𝒰 P (w g) p = limit 𝒰 P (g • y ·) p) → Tendsto (fun q => (P q.2, w q.1 q.2)) (l.curry 𝒰) (general 𝓜 V b) := by
  let j := (Galois.Point.ulim 𝒰 fun i => (P i).toPoint).toSitedFieldEmbedding fun _ _ X Y => by
    simpa using (tendsto_nhds_unique ((tendsto_sound.1 s).sup (X := X) (X' := Y) (.self trivial) (.self trivial)).tendsto_rk
      (tendsto_rk_ultralimit 𝒰 fun i => (P i).toPoint X ⊔ (P i).toPoint Y)).le
  have val i := (isValue 𝓜 (y i)).point (P i).toPoint
  obtain ⟨l, n, -, t⟩ := h.exists_filter (j := j.compPartialFieldEmb (down 𝓜)) (isValue_ultralimit (𝒰 := 𝒰) val) (fun X c => by simp only [value_const _ c]; rfl) fun t g => by
    have a := fun a => hasLim_value val (regular_K_smul (t.mem a) (t.fits a) g)
    have k := tendsto_rk_ultralimit 𝒰 fun i =>
      Lin.Sub.pi (fun a => (P i).toPoint (value 𝓜 (y i) ((t.T a).K (g • 𝓜.v.pt) (t.ψ a)))) ⊓ (P i).toPoint (down 𝓜 t.X)
    rw [ultralimit_inf, ultralimit_pi] at k
    refine ge_of_tendsto' k fun i => ?_
    rw [← (P i).toPoint.map_pi]
    refine (𝓜.v.rk_block_inf_le t.mem (fun a => (t.fits a).toWide) t.const (𝓜.cm (g • y i))).trans (.trans (le_of_eq ?_) ((P i).toPoint.le_rk_inf ..))
    rw [← 𝓜.const.rk_eq]
    simp only [Hom.map_inf, Lax.map_pi, value_K _ (t.mem _) (t.fits _), const_down t.const, const_down (𝓜.rational _ _ (t.mem _) _), Frame.block]
  refine ⟨l, n, fun w e => tendsto_general.2 ⟨fun _ m => eventually_curry_iff.2 (.of_forall fun _ => s m), fun k p X => tendsto_nhds.2 fun O o m => ?_⟩⟩
  refine eventually_curry_iff.2 (((t ⟨_, _, _, _, fun a => (p a).mem, fun a => (p a).fits, is_const 𝓜 X⟩).eventually (o.mem_nhds m)).mono fun g m =>
    tendsto_limit p (w g) X (o.mem_nhds ?_))
  have r a := (e g (p a)).trans (congrArg (ulim 𝒰) (funext fun i => congrArg (fun X => (P i).toPoint X) (value_tiny (y i) (p a) g).symm))
  rw [funext r, ← down_const 𝓜 X]; exact m

theorem exists_translate {T ψ} (h : 𝓜.v.Contacts V T ψ) (m : T ∈ 𝓜.v.frames) (f : 𝓜.S.Fits T ψ)
    (share : ∀ i, exc ((P i).red (down 𝓜 (T.K (𝓜.cm (y i)) ψ))) ((P i).red (down 𝓜 (T.K (𝓜.cm (y' i)) ψ))) < T.unit * ψ.area / 2) :
    ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, ∀ (g : 𝔾) (p : 𝓜.v.Tiny V (T.width / ψ.peak)), limit 𝒰 P ((g * u) • y ·) p = limit 𝒰 P (g • y' ·) p := by
  have e y := value_K y m f 1
  simp only [one_smul] at e
  obtain ⟨u, n, k⟩ := h.exists_translate (fun t => (s.eventually (eventually_isPair 𝓜 t)).mono fun i k => k (y i) (y' i)) (by simpa only [e])
  refine ⟨u, n, fun g p => (ultralimit_eq_iff ..).2 (Metric.tendsto_nhds.2 fun ε e => ?_)⟩
  filter_upwards [k _ ⟨_, p.mem, g, _, p.small, p.wide, rfl⟩ (regular_K_smul p.mem p.fits g) (ε / 3) (by positivity)] with i k
  erw [act_K_smul _ _ p.mem, value_tiny, value_tiny] at k
  simp only [red_eq] at k
  rw [Real.dist_0_eq_abs, abs_dist, dist_eq_two_mul_excess]
  simp only [(P i).toPoint.rk_eq, ← 𝓜.const.rk_eq (kernel ..), const_kernel, 𝓜.S.rk_K p.fits]; linarith

theorem eq_one_of_limit (v : V ∈ 𝓝 1) (h : ∀ ψ : Profile 𝔾, ψ ≠ 0 → tsupport ψ ⊆ V → ∃ w, ∀ T ∈ 𝓜.v.frames, w ≤ T.width → 𝓜.v.Contacts V T ψ)
    {g} (m : g ∈ V) (e : ∀ p : 𝓜.v.Tiny V b, limit 𝒰 P (g • y ·) p = limit 𝒰 P y p) : g = 1 := by
  classical
  by_contra n
  have := (fun _ => inferInstance : ∀ G : HaarGroup, (thin G).NeBot) 𝔾
  obtain ⟨A, a, k⟩ := exists_nhds_split_inv (isOpen_ne.mem_nhds (Ne.symm n))
  obtain ⟨ψ, z, small, fit, tiny⟩ := (thin_ne_zero.and ((thin_support v).and ((thin_support 𝓜.S.nhd_mem).and (thin_support (inv_mem_nhds_one _ a))))).exists
  obtain ⟨w, h⟩ := h ψ z small
  obtain ⟨T, mem, f, l, -⟩ := 𝓜.v.exists_fits_off Set.countable_empty fit (max w (b * ψ.peak))
  obtain ⟨δ, d, h⟩ := (h T mem (le_of_max_le_left l)).free (O := {g}) isCompact_singleton (by simpa) <| by
    rintro g rfl sub
    obtain ⟨u, q⟩ := DFunLike.ne_iff.1 z
    exact k _ (tiny (subset_tsupport _ q)) _ (tiny (@sub (u * g) (subset_tsupport _ ((by simp : ∀ (G : HaarGroup) (ψ : Profile G) (u g), ψ.about g (u * g) = ψ u) _ ψ u g |>.trans_ne q)))) (by simp)
  obtain ⟨t, h⟩ := h.exists
  let p : 𝓜.v.Tiny V b := ⟨T, ψ, mem, f, small, le_of_max_le_right l⟩
  obtain ⟨i, q, l⟩ := ((s.eventually (eventually_isPair 𝓜 t)).and (((ultralimit_le_iff ..).1 (e p).ge).eventually_lt_const d)).exists
  specialize h _ _ (q (y i) (y i)).left (q (y i) (y i)).keeps g rfl
  have e := value_tiny (y i) p 1
  simp only [one_smul] at e
  rw [← e, ← value_tiny] at l
  exact l.not_ge h

attribute [irreducible] limit

end SteinbergRankThree.Separation.Orbit
