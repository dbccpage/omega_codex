import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.FramedLattices
import Gln.GaussianModel.QuaternionForms.Tree.GenericPoints
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.GenericPoints

noncomputable section
namespace QuaternionForms.Half
open GaussianFoundations.Laurent.Label (mapOn imageOn exists_preimageOn)
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Ram
open scoped ENNReal
variable {A D₀ F D B R : Type} [VField A] [VComplete A] [Group D₀] [TopologicalSpace D₀] [MeasurableSpace D₀] [Scaled D₀] {S₀ : Scaling A D₀} {W : Ref S₀}
  [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] {S : Scaling F D} {Δ : Disc S} {Y : Shape D}
  [NRing B] [HasConst B] [NRing R] {c : Const F →ᵣ B} {d : Const F →ᵣ R} {σ : D} {X : Framed A F}

theorem mv_eq (h : Δ.Obeys Y) (z : pos σ = 0) (m : Y.rot σ ∈ Y.H) (V : Vars c d Unit) (y : Pt B) [y.IsAnchored] {p} (g : p ∈ (Δ.gauss V y 1).support) :
    mv S V σ p = p := by
  have := V.hasConst
  have far {E : Type} [VField E] {e : Const F →ᵣ 𝒪 E} (x w : Point e) {P : Profile D} (sub : support P ⊆ inertia D) (n : x.depth ≠ w.depth)
      (a : x.depth ≠ 0) (b : w.depth ≠ 0) (t : w.depth ≠ ⊤) : Δ.G P x (S.move σ w) = Δ.G P x w := by
    by_cases top : x.depth = ⊤
    · simp [Δ.G_origin_left top, expo, z]
    obtain ⟨q, k⟩ := h ![x, w] (by simp [a, b]) (by simp [top, t])
    have k' := (k.move ![1, σ]).mul_mem (g := fun i => Y.rot (![1, σ] i)) (Fin.forall_fin_two.2 ⟨Y.rot_mem 1, m⟩)
    simp only [show ∀ i, q i * (Y.u (![1, σ] i))⁻¹ * (Y.rot (![1, σ] i)).1 = q i by simp [Shape.u, z, ne_zero_of_mem_unit_sphere]] at k'
    have l : support P ⊆ unequal D (q 0) (q 1) := fun τ m => k.mem_unequal.2 (by simpa [expo, mem_inertia.1 (sub m)] using n.symm)
    simpa using (k'.G_eq l).trans (k.G_eq l).symm
  ext r a
  obtain r₀ | r₀ := le_or_gt r 0
  · simp only [← Pt.lenTo_hom, lenTo_of_nonpos r₀]
  let u (p : Pt R) := ENNReal.ofReal (p.lenTo r a)
  have i : Δ.Integrable V y u := ⟨(IsContinuousPotential.lenTo r a).isPot, have := Δ.isProbabilityMeasure_gauss (y := y) V one_pos
    (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (p.lenTo_le r₀.le a)).trans_lt (by simp)⟩
  have atoms := Measure.countable_meas_level_set_pos (μ := Δ.zeros V y u) (V.var ()).continuous_depthAt.measurable.ennreal_toReal
  refine Supplement.support_gauss_subset Δ V y one_pos (isClosed_eq ((Pt.continuous_lenTo r a).comp (Pt.continuous_comap _)) (Pt.continuous_lenTo r a))
    (closure_mono ?_ ((atoms.dense_compl ℝ).open_subset_closure_inter (isOpen_Ioi (a := 0)) (mem_Ioi.2 one_pos))) g
  refine fun s ⟨l, n⟩ => mem_of_superset (Δ.ae_gauss (y := y) V l.out) fun p ⟨o, t⟩ => show (mv S V σ p).lenTo r a = p.lenTo r a from ?_
  replace t : (V.var ()).depthAt p = .ofReal s := t
  have nz : (V.var ()).depthAt p ≠ 0 := by simpa [t] using l
  have := (V.var ()).isAnchored nz (by simp [t])
  obtain ⟨R', _, d', ⟨V'⟩⟩ : ∃ (R' : Type) (_ : NRing R') (d' : Const F →ᵣ R'), Nonempty (Vars d d' Unit) := ⟨_, _, _, ⟨.tensor d⟩⟩
  obtain ⟨i', -, map⟩ := Δ.map_zeros V' V.alg (V.second V') (by simp) (by simp) o i
  have ne : ∀ᵐ q ∂Δ.zeros V y u, ((V.var ()).depthAt q).toReal ≠ s := measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 n))
  have mem : p ∈ V.space y := ⟨o, fun _ => nz.bot_lt⟩
  have key (P : Profile D) (sub : support P ⊆ inertia D) : ∫⁻ τ, u (mv S V τ (mv S V σ p)) ∂P.measure = ∫⁻ τ, u (mv S V τ p) ∂P.measure := by
    have e (τ) : mv S V τ p = (V'.point p (S.move τ (V.var ()))).comap (V.second V') := congrArg p.comap (show _ = NHom.comp _ (V.second V') from 
      V.hom_ext (fun b => by simp; exact (V'.lift_alg (.id R) (fun _ => S.move τ (V.var ())) (fun _ => rfl) _).symm)
        fun i b => by simp; exact (V'.lift_var (.id R) (fun _ => S.move τ (V.var ())) (fun _ => rfl) i b).symm)
    have pj := Δ.poisson_jensen V' (P := P) (z := S.move σ (V.var ())) (by simpa [expo, z]) i'
    simp only [mv_mv]
    simp only [e, S.move_move] at pj ⊢
    rw [pj, Δ.poisson_jensen V' nz i']
    refine congrArg _ (lintegral_congr_ae ?_)
    filter_upwards [Δ.ae_zeros, ae_of_ae_map (Pt.continuous_comap _).aemeasurable (map ▸ ne)] with q m n
    have dep (x : Point d') : (x.map q.hom).depth = x.depthAt q := by rw [← x.depthAt_pt, q.pt_hom]
    rw [depthAt_comap (V'.var ())] at n
    rw [Δ.greenAt_eq_green_map, Δ.greenAt_eq_green_map]
    refine far _ ((V'.old (V.var ())).map q.hom) sub ?_ ?_ ?_ ?_ <;> simp only [dep, depthAt_of_mem_space m, t]
    exacts [fun e => n (by simp [e, l.out.le]), (m.2 ()).ne', t ▸ nz, by simp]
  have le {f g : D → ℝ≥0∞} (c : Continuous f) (k : Continuous g) (e : ∀ P : Profile D, support P ⊆ inertia D → ∫⁻ τ, f τ ∂P.measure = ∫⁻ τ, g τ ∂P.measure) :
      f 1 ≤ g 1 := not_lt.1 fun l => by
    obtain ⟨r, x, y⟩ := exists_between l
    obtain ⟨P, one, sub, -⟩ := Profile.exists_bump (isCompact_singleton (x := (1 : D)))
      (Scaled.Discrete.isOpen.inter ((isOpen_Iio.preimage k).inter (isOpen_Ioi.preimage c))) (singleton_subset_iff.2 ⟨one_mem _, x, y⟩)
    replace sub := (subset_tsupport _).trans sub
    have ae := P.ae_pos.mono fun _ l => (sub l.ne').2
    have : P ≠ 0 := by rintro rfl; simp at one
    exact (lintegral_strict_mono (Measure.measure_univ_pos.1 (by simpa [P.measure_univ, Profile.mass_pos])) c.aemeasurable
      (ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, y.ne_top]) (lintegral_mono_ae (g := fun _ => r) (ae.mono fun _ m => m.1.le)))
        (ae.mono fun _ m => m.1.out.trans m.2)).ne' (e P fun _ m => (sub m).1)
  have cont {p} (m : p ∈ V.space y) : Continuous fun τ => u (mv S V τ p) := ENNReal.continuous_ofReal.comp ((Pt.continuous_lenTo r a).comp (continuous_mv m))
  simpa [u, Pt.lenTo_nonneg, r₀.le] using le_antisymm (le (cont (mv_mem mem)) (cont mem) key) (le (cont mem) (cont (mv_mem mem)) fun P s => (key P s).symm)

variable {c₀ : Const A →ᵣ Const F} (self : W.Differ X X 1) (const : ∀ q, X.1.const q = 𝒪.ofConst F (c₀ q))

theorem Ref.differ_self (W : Ref S₀) : W.Differ (.point A) (.point A) 1 := by
  have {r} {j : A →ₒ A} (s : Scales r j) (e : j = .id A) : Framed.map (.point A) s = .point A := by subst e; rfl
  have k := W.differ_point 1 ⟨expPosition_pos _, S₀.v_apply 1⟩
  rwa [this _ (by ext; simp), show W.Y.rot 1 = 1 from (W.Y.hom W.rigid.bot).map_one, inv_one] at k

include self const

theorem turn_eq_one (h : Δ.Obeys Y) (z : pos σ = 0) (m : Y.rot σ ∈ Y.H) {r t} {s : Scales r (S σ)} (k : W.Differ X (X.map s) t) : t = 1 := by
  have lat := X.1.isLattice default
  obtain ⟨χ, y, x⟩ := Periods.exists_pair c₀ (𝒪.ofConst A) (𝒪.ofConst F).toAct (X.1.act default) (by simpa [const, eq_comm] using lat.const) NHom.toAct_apart
  have : χ.Unital := ⟨by simpa using (Periods.agrees_iff (ρ := χ.comp (RTensor₂.inl _ _).toAct).2 y).one⟩
  have := (Vars.tensor c₀).hasConst
  let w := (Point.id A).map (RTensor₂.inr c₀ (𝒪.ofConst A))
  obtain ⟨y, g⟩ := (lat.ae_good (x := w) x).exists
  have := w.isAnchored g.1 g.2
  let V := Vars.tensor (RTensor₂.inl c₀ (𝒪.ofConst A))
  have := Δ.isProbabilityMeasure_gauss (y := y) V one_pos
  obtain ⟨p, ⟨o, t⟩, sup⟩ := ((Δ.ae_gauss (y := y) V one_pos).and Measure.support_mem_ae_of_innerRegular).exists
  refine isConj_one_right.1 (W.differ_self.isConj (a := Scales.id) self W.differ_self k (V.alg.comp w.hom) (V.var ()).hom _ (fun q => ?_)
    (fun q => by simp; rfl) (fun q => by simp; rfl) (mv_eq h z m V y sup) ?_ ?_)
  · rw [const, Point.const, ← V.alg_const]; exact congrArg V.alg (RTensor₂.inr_base ..).symm
  · rw [← o] at g; simpa only [Good, Point.depthAt_comap] using! g
  · rw [Good, Point.depthAt_comap, show ((Point.id F).map (V.var ()).hom).depthAt p = _ from t]; simp

theorem rot_eq_one (Δ : Disc S) (inj : Injective (pos : D → ℝ)) (c : Const F →ᵣ Const A) (back : ∀ q, c (c₀ q) = q) {τ} (z : pos τ = 0) : W.Y.rot τ = 1 := by
  have s : Scales 1 (S₀ τ) := ⟨one_pos, by simpa [expo, z] using S₀.v_apply τ⟩
  have fix (q) : s.int (𝒪.ofConst A q) = 𝒪.ofConst A q := 𝒪.ext (S₀.const τ q.mem)
  let V := Vars.tensor ((𝒪.ofConst A).comp c)
  let o := Δ.residue.origin ((𝒪.ofConst A).comp c)
  obtain ⟨p, g⟩ := exists_generic Δ V (y := .ground A) (a := o) (by simp [o]) one_pos
  obtain ⟨φ, alg, var⟩ : ∃ φ : _ →ᵣ _, (∀ b, φ (V.alg b) = V.alg (s.int b)) ∧ ∀ b, φ (V.var () b) = V.var () b :=
    ⟨V.lift (V.alg.comp s.int) V.var fun q => (congrArg V.alg (fix _)).trans (V.alg_const q), fun _ => V.lift_alg .., fun _ => V.lift_var ..⟩
  obtain ⟨σ, e⟩ := g.unique (g.comap (V' := V) (β := s.int) (φ := φ) (a' := o) (y' := .ground A)
    (Pt.ext (funext₂ fun r a => (s.lenTo_map r a).trans (by simp [Pt.ground]))) alg var fun _ => fix _)
  rw [show σ.1 = 1 from inj (σ.2.trans pos_one.symm), mv_one] at e
  refine inv_eq_one.1 (isConj_one_left.1 (W.differ_self.isConj (b := Scales.id) self (W.differ_point τ s) self V.alg (V.var ()).hom φ (fun q => ?_)
    alg var e.symm ?_ ?_))
  · rw [const, Point.const, ← V.alg_const]; exact congrArg (V.alg <| 𝒪.ofConst A ·) (back q)
  · rw [show p.comap V.alg = _ from g.mem.1]; simp [Good, Pt.ground, Point.depth]
  rw [Good, Point.depthAt_comap]
  refine ⟨(g.mem.2 ()).ne', fun (t : (V.var ()).depthAt p = ⊤) => ?_⟩
  rw [← p.pt_hom, Point.depthAt_pt] at t
  have := (g.overlap g.depth).trans_le (min_le_right ..)
  rw [pot, Δ.greenAt_eq_green_map, Δ.G_origin_right (by rw [← Point.depthAt_pt, p.pt_hom, depthAt_of_mem_space g.mem]; simp [o]), t] at this
  simp [mass_unit] at this

end QuaternionForms.Half
