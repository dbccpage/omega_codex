import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.GenericPoints
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Divergence

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion Supplement
open scoped ENNReal

variable {F E E' D B B' R R' ι : Type} [VField F] [VComplete F] [VField E] [VField E'] [NRing B] [HasConst B] [NRing B'] [HasConst B'] [NRing R] [NRing R']
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {c : Const F →ᵣ 𝒪 E} {σ : D} {Δ : Disc S} {Z : Shape D} {s : ℝ}

namespace Supplement
omit [VComplete F]
variable {c : Const F →ᵣ B} {d : Const F →ᵣ R} {c' : Const F →ᵣ B'} {d' : Const F →ᵣ R'} (T : SeriesSpace F) (V : Vars c d Unit) {y : Pt B}

theorem support_gauss [y.IsAnchored] (V' : Vars c' d' Unit) (β : B →ᵣ B') (φ : R →ᵣ R') {y' : Pt B'} (e : y'.comap β = y) (h : 0 < s)
    (a : ∀ b, φ (V.alg b) = V'.alg (β b) := by simp) (k : ∀ b, φ (V.var () b) = V'.var () b := by simp) :
    (T.gauss V y s).support = Pt.comap φ '' (T.gauss V' y' s).support := by
  rw [← T.map_gauss V V' β φ a k e h, support_map (Pt.continuous_comap φ)]

theorem of_support [y.IsAnchored] (h : 0 < s) {p : Pt R} (m : p ∈ (T.gauss V y s).support) : p.comap V.alg = y ∧ V.t p = .ofReal s :=
  Measure.support_subset_of_isClosed ((isClosed_eq (Pt.continuous_comap _) continuous_const).and
    (isClosed_eq (Point.continuous_depthAt _) continuous_const)) (T.ae_gauss V h) m

theorem nonempty_support (y : Pt B) [y.IsAnchored] (h : 0 < s) : (T.gauss V y s).support.Nonempty :=
  have := T.isProbabilityMeasure_gauss V (y := y) h
  nonempty_of_mem Measure.support_mem_ae_of_regular

omit [HasConst B] in
theorem comap_second (W : Vars d d' Unit) {p : Pt R'} (e : (W.var ()).EqAt (W.old (V.var ())) p) : p.comap (V.second W) = p.comap W.alg := by
  rw [Pt.comap_eq, Pt.comap_eq W.alg]
  exact congrArg _ (V.hom_ext (by simp) fun _ a => by simpa using congrArg (·.hom a) e)

theorem exists_vars (c : Const F →ᵣ B) : ∃ (R : Type) (_ : NRing R) (_ : HasConst R) (d : Const F →ᵣ R), Nonempty (Vars c d Unit) :=
  ⟨_, _, (Vars.tensor c).hasConst, _, ⟨.tensor c⟩⟩

theorem exists_near {X : Type} [MetricSpace X] {K : Set X} (k : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∃ n : ℕ, ∀ a : ℕ → X, (∀ i, a i ∈ K) → ∃ i < n, ∃ j > i, dist (a i) (a j) < ε := by
  obtain ⟨t, -, h⟩ := k.elim_nhds_subcover (Metric.ball · (ε / 2)) fun _ _ => Metric.ball_mem_nhds _ (half_pos p)
  refine ⟨t.card + 1, fun a m => ?_⟩
  choose f mem b using fun i => mem_iUnion₂.1 (h (m i))
  obtain ⟨i, mi, j, mj, n, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (t.card + 1)) (t := t) (f := f) (by simp) fun i _ => mem i
  have d : dist (a i) (a j) < ε := (dist_triangle_right _ _ (f i)).trans_lt ((add_lt_add (b i) (e ▸ b j)).trans_eq (add_halves ε))
  rcases n.lt_or_gt with l | l
  exacts [⟨i, Finset.mem_range.1 mi, j, l, d⟩, ⟨j, Finset.mem_range.1 mj, i, l, dist_comm (a i) _ ▸ d⟩]

end Supplement

namespace PreDisc.Obeys

local instance : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

variable {x : ι → Point c} {a b : ι → ℍ} {i j : ι} (h : Δ.Obeys Z) (l : Scaled.Line D) (n : Z.image (inertia D) ≠ ⊤)
include h l n

theorem eq_of_places (p : Δ.Places Z x a) {g : S3} (m : g ∈ Z.H) (e : a i = a j * g.1) : x i = x j := by
  have _ := h
  by_contra ne
  have : {σ | x i = S.move σ (x j)}.Subsingleton := fun _ e _ f => S.move_injective (p.depth_ne_top j) (Eq.trans (.symm e) f)
  obtain ⟨K, k, s, c⟩ := local_compact_nhds (this.isClosed.compl_mem_nhds (x := 1) (by simpa using ne))
  have le : Z.measure (a i) (a j) ≤ Δ.green (x i) (x j) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_unequal l (p.ne_zero i) (p.ne_zero j)), ← p.green]; exact Measure.restrict_le_self
  have f : Z.measure (a i) (a j) = Z.measure (a j * 1) (a j * 1) :=
    congrArg (haar D).withDensity (funext fun _ => by rw [e, mul_one]; exact newton_mul_mem_left m ..)
  rw [f, Z.measure_mul_left _ _ (p.ne_zero j)] at le
  exact not_finiteAt l n ⟨K, k, ENNReal.lt_top_of_mul_ne_top_right ((le K).trans_lt (Δ.green_lt_top c s)).ne (by simp)⟩

theorem eq_one (z : pos σ = 0) (m : Z.rot σ ∈ Z.H) : σ = 1 :=
  S.move_injective (h.places_id.depth_ne_top ()) <| h.eq_of_places l n ((h.places_id.comp fun _ => ()).move id) (mul_mem Z.rot_one_mem (inv_mem m))
    (by simp [Shape.u, z, ne_zero_of_mem_unit_sphere])

theorem pole_iff (p : Δ.Places Z x a) : x i = S.move σ (x j) ↔ ∃ g ∈ Z.H, a i = a j * (Z.u σ)⁻¹ * g.1 := by
  have q := (p.comp ![i, j]).move ![1, σ]
  have ne : Z.H ≠ ⊤ := ne_top_of_le_ne_top n (Z.H_le_image _)
  have e : newton Z.H (a i * (Z.u 1)⁻¹) (a j * (Z.u σ)⁻¹) = newton Z.H (a i) (a j * (Z.u σ)⁻¹) := by
    simpa [Shape.u] using newton_mul_mem_left (inv_mem Z.rot_one_mem) (a i) (a j * (Z.u σ)⁻¹)
  rw [← newton_eq_top_iff ne, ← e, ← S.move_one (x i)]
  refine ⟨fun f => ?_, fun f => let ⟨g, m, f⟩ := (newton_eq_top_iff ne).1 f; h.eq_of_places l n q (i := 0) (j := 1) m f⟩
  have r : Δ.Places Z (fun _ : Fin 2 => S.move σ (x j)) _ := (funext (Fin.forall_fin_two.2 ⟨f, rfl⟩) :
    (fun k => S.move (![1, σ] k) ((x ∘ ![i, j]) k)) = fun _ => S.move σ (x j)) ▸ q
  have := (congrFun (r.density_eq (q.comp fun _ => 1) 0 1) 1).trans ((density_self_eq_top (q.ne_zero 1)).2 ne)
  simpa [(rep_one Z).density] using this

section
variable {c : Const F →ᵣ B} {d : Const F →ᵣ R}

theorem exists_generic_self (V : Vars (𝒪.ofConst F) d Unit) (y : Pt (𝒪 F)) [y.IsAnchored] (p : 0 < s) (t : (Point.id F).depthAt y = .ofReal s) :
    ∃ q ∈ (Δ.gauss V y s).support, (V.var ()).EqAt (V.old (.id F)) q := by
  have many (k : ℕ) : ∃ (B : Type) (_ : NRing B) (_ : HasConst B) (c : Const F →ᵣ B) (x : ℕ → Point c) (q : Pt B), (∀ i, (x i).depthAt q = .ofReal s) ∧
      ∀ i < k, ∀ j > i, q.comap (V.lift (x j).hom fun _ => x i) ∈ (Δ.gauss V y s).support := by
    induction k with
    | zero => exact ⟨_, _, inferInstance, _, fun _ => .id F, y, fun _ => t, by simp⟩
    | succ k ih =>
      obtain ⟨B, _, _, c, x, q, e, g⟩ := ih
      obtain ⟨R', _, _, d', ⟨W⟩⟩ := exists_vars c
      have := (x 0).isAnchored (y := q) (by simp [e, p]) (by simp [e])
      obtain ⟨r, m⟩ := nonempty_support Δ.toSeriesSpace W q p
      obtain ⟨o, f⟩ := of_support _ W p m
      refine ⟨R', _, ‹_›, d', fun i => i.casesOn (W.var ()) fun i => W.old (x i), r, ?_, ?_⟩
      · rintro (_ | i)
        exacts [f, (depthAt_eq_depthAt_comap ..).trans (o ▸ e i)]
      rintro i a (_ | j) b
      · omega
      obtain _ | i := i
      · have : q.comap (x j).hom = y := by rw [Pt.comap_eq, ← y.pt_hom, NHom.pt_eq_iff_depth]; exact (e j).trans t.symm
        exact (support_gauss _ V W (x j).hom (V.lift (W.old (x j)).hom fun _ => W.var ()) this p).ge ⟨r, m, rfl⟩
      · convert g i (by omega) j (by omega) using 1
        rw [← o, Pt.comap_comap]
        exact congrArg r.comap (V.hom_ext (by simp) (by simp))
  have near (k : ℕ) : ∃ q ∈ (Δ.gauss V y s).support, ∃ a, Δ.PlacesAt Z ![V.var (), V.old (.id F)] q a ∧ dist (a 0) (a 1) < 1 / (k + 1) := by
    obtain ⟨N, f⟩ := exists_near (isCompact_sphere (0 : ℍ) √s⁻¹) (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨B, _, _, c, x, q, e, g⟩ := many N
    have e' i : ((x i).map q.hom).depth = _ := e i
    obtain ⟨a, r⟩ := h (fun i => (x i).map q.hom) (fun i => by simp only [e']; simp [p]) fun i => by simp only [e']; simp
    obtain ⟨i, u, j, w, d⟩ := f a fun i => by rw [mem_sphere_zero_iff_norm, r.norm_eq, e', ENNReal.toReal_ofReal p.le]
    refine ⟨_, g i u j w, _, Disc.placesAt_comap.2 ((r.comp ![i, j]).of_pt (congrArg _ (ConfigurationRing.hom_ext (fun a => ?_) (by simp)))), d⟩
    simp only [ConfigurationRing.lift_base, NHom.comp_apply]
    rw [← V.alg_const, V.lift_alg, Point.const]
  choose q m b r d using near
  obtain ⟨q₀, m₀, tq⟩ := Measure.isClosed_support.isCompact.ultrafilter_le_nhds ((Ultrafilter.of atTop).map q) (tendsto_principal.2 (.of_forall m))
  obtain ⟨o, f⟩ := of_support _ V p m₀
  obtain ⟨a, k, tb⟩ := Disc.exists_tendsto_places (x := ![V.var (), V.old (.id F)]) (l := .of atTop) tq (by simp [f, depthAt_eq_depthAt_comap, o, t, p])
    (by simp [f, depthAt_eq_depthAt_comap, o, t]) (.of_forall r)
  exact ⟨q₀, m₀, h.eq_of_places l n k (i := 0) (j := 1) (one_mem _) (by
    simpa using le_of_tendsto_of_tendsto' ((tb 0).dist (tb 1)) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)) (d · |>.le))⟩

theorem exists_generic (V : Vars c d Unit) {y : Pt B} {z : Point c} (p : 0 < s) (t : z.depthAt y = .ofReal s) :
    ∃ q ∈ (Δ.gauss V y s).support, (V.var ()).EqAt (V.old z) q := by
  obtain ⟨R', _, _, d', ⟨W⟩⟩ := exists_vars (𝒪.ofConst F)
  have e : (Point.id F).depthAt (y.comap z.hom) = .ofReal s := (Point.depthAt_comap ..).trans t
  have := (Point.id F).isAnchored (y := y.comap z.hom) (by rw [e]; simp [p]) (by rw [e]; simp)
  obtain ⟨_, m, f⟩ := h.exists_generic_self l n W _ p e
  obtain ⟨q, k, rfl⟩ := (support_gauss _ W V z.hom (W.lift (V.old z).hom fun _ => V.var ()) rfl p).le m
  exact ⟨q, k, Point.ext fun a => by simpa using congrArg (·.hom a) f⟩

theorem mem_support (V : Vars c d Unit) {y : Pt B} [y.IsAnchored] {q : Pt R} (o : q.comap V.alg = y) (p : 0 < s) (t : V.t q = .ofReal s) :
    q ∈ (Δ.gauss V y s).support := by
  have := V.hasConst
  have := (V.var ()).isAnchored (y := q) (by simp [t, p]) (by simp [t])
  obtain ⟨R', _, _, d', ⟨W⟩⟩ := exists_vars d
  obtain ⟨r, m, e⟩ := h.exists_generic l n W p t
  exact (support_gauss _ V W V.alg (V.second W) o p).ge ⟨r, m, (comap_second V W e).trans (of_support _ W p m).1⟩

theorem extension_eq (r : Z.Rigid) (V : Vars c d Unit) {z : Point c} {q q' : Pt R} {a : Fin 2 → ℍ} (o : q.comap V.alg = q'.comap V.alg)
    (k : Δ.PlacesAt Z ![V.var (), V.old z] q a) (k' : Δ.PlacesAt Z ![V.var (), V.old z] q' a) : q = q' := by
  have := V.hasConst
  have := (V.var ()).isAnchored (k.depth_ne_zero 0) (k.depth_ne_top 0)
  have := z.isAnchored ((depthAt_eq_depthAt_comap V z q').symm.trans_ne (k'.depth_ne_zero 1)) ((depthAt_eq_depthAt_comap V z q').symm.trans_ne (k'.depth_ne_top 1))
  have p : 0 < (‖a 0‖ ^ 2)⁻¹ := by have := k.ne_zero 0; positivity
  obtain ⟨R', _, _, d', ⟨W⟩⟩ := exists_vars d
  obtain ⟨w, m, e'⟩ := (support_gauss _ V W V.alg (V.second W) o p).le (h.mem_support l n V rfl p (k'.depth 0))
  have e := (of_support _ W p m).1
  let x := ![W.var (), W.old (V.var ()), W.old (V.old z)]
  rw [← e, Disc.placesAt_comap] at k
  rw [← e', Disc.placesAt_comap] at k'
  replace k : Δ.PlacesAt Z (x ∘ ![1, 2]) w a := k.of_pt (congrArg _ (ConfigurationRing.hom_ext (by simp) (by simp [x])))
  replace k' : Δ.PlacesAt Z (x ∘ ![0, 2]) w a := k'.of_pt <| congrArg _ <| ConfigurationRing.hom_ext
    (fun a => by simp only [ConfigurationRing.lift_base, NHom.comp_apply]; rw [← V.alg_const, V.lift_alg]; simp) (by simp [x])
  obtain ⟨b, f⟩ := h (fun i => (x i).map w.hom) (fun | 0 => k'.depth_ne_zero 0 | 1 => k.depth_ne_zero 0 | 2 => k.depth_ne_zero 1)
    fun | 0 => k'.depth_ne_top 0 | 1 => k.depth_ne_top 0 | 2 => k.depth_ne_top 1
  rw [← e, ← e', comap_second V W (h.eq_of_places l n f (i := 0) (j := 1) (one_mem _) _)]
  simpa using (k'.eq_mul (f.comp ![0, 2]) r 1 0).trans (k.eq_mul (f.comp ![1, 2]) r 1 0).symm

end

theorem green_eq (p : Δ.Places Z x a) (i j) :
    (Δ.green (x i) (x j)).restrict {σ | x i ≠ S.move σ (x j)} = Z.measure (a i) (a j) := by
  have fin σ : x i ≠ S.move σ (x j) ↔ Z.density (a i) (a j) σ ≠ ⊤ :=
    ((h.pole_iff l n p).trans (newton_eq_top_iff (ne_top_of_le_ne_top n (Z.H_le_image _))).symm).not
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {σ | x i ≠ S.move σ (x j)})
    ((ae_unequal (Z := Z) l (p.ne_zero i) (p.ne_zero j)).mono fun σ m => (fin σ).2 (Z.density_ne_top m)), eq_comm]
  refine Profile.restrict_eq_restrict (by simp only [fin]; exact isOpen_ne_fun (by fun_prop) continuous_const) (fun K s c => Δ.green_lt_top c s) fun P s => ?_
  obtain ⟨R, _, _, d, ⟨V⟩⟩ := exists_vars c
  have z : 0 < (‖a i‖ ^ 2)⁻¹ := by have := p.ne_zero i; positivity
  obtain ⟨q, m, e⟩ := h.exists_generic l n V (y := .ground E) (z := x i) z ((Point.depthAt_pt ..).trans (p.depth i))
  have o := (of_support _ V z m).1
  have pt : q.comap ((V.var ()).pair (V.old (x j))) = ((x i).pair (x j)).pt := by
    rw [ConfigurationRing.comap_congr (x := ![V.var (), V.old (x j)]) (y := ![V.old (x i), V.old (x j)]) (Fin.forall_fin_two.2 ⟨e, rfl⟩)]
    refine Eq.trans ?_ (congrArg (Pt.comap ((x i).pair (x j))) o)
    rw [Pt.comap_comap]
    exact congrArg q.comap (ConfigurationRing.hom_ext (by simp) (by simp))
  have k : Δ.PlacesAt Z ![V.var (), V.old (x j)] q (a ∘ ![i, j]) := by
    rw [← Disc.placesAt_comap_lift, pt, Disc.placesAt_lift]
    convert p.comp ![i, j]
    simp [funext_iff]
  obtain ⟨u, w, _, t, f, g⟩ := exists_limit h k
    (Measure.support_subset_of_isClosed isClosed_closure (mem_of_superset (h.ae_exact V _ z (x j)) subset_closure) m)
  replace g := g P fun σ m e => by
    have : Δ.greenAt (V.var ()) (V.old (x j)) q {σ} = ⊤ := by rw [Δ.greenAt_eq]; exact Δ.green_pole (k.depth_ne_zero 1) e
    rw [greenAt, pt] at this
    exact (Δ.green_lt_top isCompact_singleton (by simpa using s m)).ne this
  have := tendsto_nhds_unique ((Z.continuousAt_lintegral fun σ m => f ▸ (fin σ).1 (s m)).tendsto.mono_left t) g
  rwa [f, GAt, greenAt, pt, ← Z.lintegral_measure] at this

theorem crossing_eq : Δ.crossing = Z.measure 1 1 := by
  rw [← h.green_eq l n h.places_id () (), PreDisc.crossing]
  congr 1; ext σ
  simpa [eq_comm] using ((S.move_injective (h.places_id.depth_ne_top ())).ne_iff (x := 1) (y := σ)).symm

theorem eq_of_rigid_of_placesAt (r : Z.Rigid) {p q : Pt (ConfigurationRing F ι)} (k : Δ.PlacesAt Z (ConfigurationRing.var F) p a) (k' : Δ.PlacesAt Z (ConfigurationRing.var F) q a) : p = q := by
  have sub {ι κ : Type} {p : Pt (ConfigurationRing F ι)} {a} (k : Δ.PlacesAt Z (ConfigurationRing.var F) p a) (f : κ → ι) :
      Δ.PlacesAt Z (ConfigurationRing.var F) (p.comap (ConfigurationRing.lift fun i => ConfigurationRing.var F (f i))) (a ∘ f) := Disc.placesAt_comap_lift.2 (k.comp f)
  suffices ∀ (ι : Type) [Finite ι], ∀ {p q : Pt (ConfigurationRing F ι)} {a}, Δ.PlacesAt Z (ConfigurationRing.var F) p a → Δ.PlacesAt Z (ConfigurationRing.var F) q a → p = q from
    ConfigurationRing.eq_of_finite fun s => this s (sub k _) (sub k' _)
  refine Finite.induction_empty_option (fun {ι κ} e ih p q a k k' => ?_) (fun _ _ => ConfigurationRing.eq_of_depth isEmptyElim) fun {ι} _ ih p q a k k' => ?_
  · have : (ConfigurationRing.lift fun i => ConfigurationRing.var F (e i)).comp (ConfigurationRing.lift fun i => ConfigurationRing.var F (e.symm i)) = .id _ := ConfigurationRing.hom_ext (by simp) (by simp)
    simpa [this] using congrArg (Pt.comap (ConfigurationRing.lift fun i => ConfigurationRing.var F (e.symm i))) (ih (sub k e) (sub k' e))
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ConfigurationRing.eq_of_depth fun i => (k.depth i).trans (k'.depth i).symm
  have e : ![(Vars.option F ι).var (), (Vars.option F ι).old (ConfigurationRing.var F i)] = ConfigurationRing.var F ∘ ![none, some i] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, Point.ext (by simp)⟩)
  exact h.extension_eq l n r (.option F ι) (z := ConfigurationRing.var F i) (a := a ∘ ![none, some i]) (ih (sub k some) (sub k' some)) (e ▸ k.comp _) (e ▸ k'.comp _)

theorem pt_eq_iff (r : Z.Rigid) (p : Δ.Places Z x a) {c' : Const F →ᵣ 𝒪 E'} {y : ι → Point c'} (q : Δ.Places Z y b) :
    (ConfigurationRing.lift x).pt = (ConfigurationRing.lift y).pt ↔ ∃ g : S3, ∀ i, b i = g.1 * a i :=
  ⟨fun e => p.unique (q.of_pt e) r, fun ⟨g, e⟩ => h.eq_of_rigid_of_placesAt l n r (Disc.placesAt_lift.2 (p.rotate g)) (Disc.placesAt_lift.2 (funext e ▸ q))⟩

end PreDisc.Obeys
end QuaternionForms
