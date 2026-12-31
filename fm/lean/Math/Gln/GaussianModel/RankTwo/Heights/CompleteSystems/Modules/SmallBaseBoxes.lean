import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.CastelnuovoBound
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Countable.ProductCover
import Gln.GaussianModel.MaassForms.Variety.Cut.Degree
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor

namespace RankTwoForms.Heights.Complete.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Varieties

variable {Ω : Lin} [Tensor Ω] {S : GenericSurface Ω} {y y' z ε : ℝ} {O : Sys Ω} {T B : ℕ → Sys Ω}

theorem small_of_eq {N A N' A' C D : Ω.Sub Unit} (s : Near.Small S y (sys N A)) (o : (sys N' A').Over S.const ⊤) (c : S.const C) (d : S.const D)
    (e : N' ⊓ A' = (N ⊓ A ⊔ D) ⊓ C) (l : y * exc N A ≤ y' * exc N' A') : Near.Small S y' (sys N' A') := ⟨o, fun u i Λ p => by
  have t := s.tilt u i Λ p
  rw [SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, ← (S.height i).emb.map_inf trivial trivial, ← Hom.map_inf, Emb.excess_hom_eq, div_le_iff₀] at t ⊢
  · rw [e, Hom.map_inf, Hom.map_sup, (S.height i).emb.map_inf trivial trivial, (S.height i).emb.map_sup trivial trivial]
    have := u.pos i
    grw [tiltHt_inf_neutral p ((S.height i).neutral (S.const_act u c)), tiltHt_sup_neutral p ((S.height i).neutral (S.const_act u d)), t, mul_assoc, l, mul_assoc]
  exacts [by simpa using o.pos, by simpa using s.over.pos]⟩

theorem small_one (p : 0 ≤ y) : Near.Small S y (sys ⊤ ⊥) := small_of_eq (Near.Small.one S) .one (Class.top _) (Class.bot _) (by simp) (by simpa)

theorem source_eq {X : Sys Ω} (h : X.size = 1) : X.source = ⊤ := eq_of_le_of_rk_le le_top ((rk_le_one _).trans h.ge)

variable (S) in
def IsBoxes (z ε : ℝ) (s : Multiset Member) : Prop := ∀ u : Member, (∀ i, u.scale i = 1) → Descent.IsBox S z ε (S.prod (s.map (· * u)))

variable (S) in
theorem eventually_isBox (p : 0 < z) (e : 0 < ε) : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, IsBoxes S z ε (Member.block 0 z ρ n + Member.block 1 z ρ n) := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 3 by positivity)] with ρ ⟨lo, hi⟩
  filter_upwards [Bases.isBox_pow S.over_sys (fun _ => S.even_member) (lt_min e (div_pos e p)), eventually_gt_atTop 0] with n h o u one
  have k i j : n * (.axis i (z / n) (ρ / n) * u).scale j = if j = i then z else ρ := by
    rw [Member.mul_scale, one, Member.axis_scale (by positivity) (by positivity)]; split_ifs <;> field_simp
  have := (h (.axis · (z / n) (ρ / n) * u) ε (fun i => by rw [k, ite_eq_left rfl]; exact (le_div_iff₀ p).1 (min_le_right ..))
    fun i j n => by rw [k, ite_eq_right n]; linarith).mono le_rfl (min_le_left ..)
  simp only [k, ite_true] at this
  exact ⟨_, this, by simp [Member.block]⟩

variable [GaussianFoundations.Complete Ω]

theorem small_fill (s : Near.Small S y O) : Near.Small S y (O.fill S.const) := by
  have o := Cut.over_fill S.rich le_top s.over
  obtain ⟨N, A, Z, -, z, c, rfl, e⟩ := Cut.exists_fill S.rich s.over.source
  exact e ▸ small_of_eq s (e ▸ o) (Class.top _) z (inf_comm ..) (by rw [Cut.excess_top_inf_sup_of_isCompl c])

theorem small_layer {s ν ν'} (p : 0 ≤ ν) (q : 0 ≤ ν') (o : (layerOf S.const (S.prod s) ν ν').Over S.const ⊤)
    (l : Member.weight s * (S.prod s).rank ≤ y * (layerOf S.const (S.prod s) ν ν').rank) : Near.Small S y (layerOf S.const (S.prod s) ν ν') := by
  have x := S.over_prod s
  have small : Near.Small S (Member.weight s) (S.prod s) := ⟨x, fun u i Λ l => by
    have := u.pos i
    grw [S.act_prod, S.tilt_prod _ _ l, ← Member.total_le_weight, ← Member.degree_le_total s i]; simp [mul_comm]⟩
  exact small_of_eq ((S.prod s).sys_source.symm ▸ small) o (isMinimiser x.source p _).3 (isMinimiser x.source q _).3
    (by rw [inf_comm, source_eq (X := S.prod s) (by simp), top_inf_eq]) (by simpa only [layerOf, Sys.rank_sys] using! l)

theorem box_fill (b : S.variety.family.Box T 0) : S.variety.family.Box (fun n => (T n).fill S.const) 0 :=
  Even.box (i := 0) ⟨b.even.over.mono fun _ => Cut.over_fill S.rich le_top, fun i ε e => by
    filter_upwards [b.even.over, b.even.even i ε e] with n o v
    obtain ⟨J, -, e, v⟩ := Cut.even_fill S.rich o v (by simpa using e.le)
    rw [← e]
    exact (Height.even_sys _ (Class.top _) trivial).2 (by simpa using v)⟩ fun _ _ => rfl

variable (S) in
theorem exists_absorbed : ∃ X, S.variety.family.Over X ∧ ∀ {T κ z}, S.variety.family.IsPad T κ (fun _ => z) → S.variety.family.Absorbed (T * X) κ →
    Tendsto (fun n => (T n, κ n)) (hyperfilter ℕ) (S.variety.pads z) := by
  obtain ⟨m, cover⟩ := S.exists_covering_members
  obtain ⟨B, b⟩ := S.variety.family.exists_box (a := 1) (by simp)
  have w (s) := S.variety.modest (S.over_prod (.map m s))
  obtain ⟨Y, y, all⟩ := exists_absorbed_all fun p : _ × ℕ => (w p.1).over.mul (b.even.over.pow p.2)
  refine ⟨Y, y, fun {T κ z} t a _ h => ?_⟩
  obtain ⟨X, x, h⟩ := S.variety.exists_fits_pads h
  refine h t b fun ε e => ?_
  obtain ⟨s, c⟩ := cover X x (ε ^ 2 / 4) (by positivity)
  refine ((w s).fits t b (fun k => all t a (s, k)) _ (half_pos e)).mono fun k few => ?_
  have o {Y} (y : S.variety.family.Modest Y) := (t.box.even.over.mul y.over).mul (b.even.over.pow k)
  suffices _ ≤ S.variety.family.hullIn (T * (fun _ => S.prod (.map m s)) * B ^ k) κ (k ^ 2 / (ε / 2)) + ε / 2 * k ^ 2 from le_trans this (by linarith)
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (o (S.variety.modest x)) t.unit_pos (by positivity))
    ((tendsto_hullIn (o (w s)) t.unit_pos (by positivity)).add_const _) ?_
  filter_upwards [t.box.even.over.mul (b.even.over.pow k)] with n o
  have := t.unit_pos n
  simp only [Pi.mul_apply, mul_right_comm (T n) _ ((B ^ k) n), mul_comm (T n * (B ^ k) n)] at o ⊢
  have le : k ^ 2 / ε * κ n ≤ k ^ 2 / (ε / 2) * κ n := by gcongr; linarith
  rw [div_add' _ _ _ this.ne']
  gcongr
  refine (Sys.hull_mono (by positivity) le).trans ((c _ o _ (by positivity)).trans_eq ?_)
  congr 1; field_simp; ring

theorem exists_small_tendsto_pads (b : S.variety.family.Box B fun _ => z) (p : 0 < z) (q : 0 < y) : ∃ (A : ℕ → Ω.Sub Unit) (κ : ℕ → ℝ), (∀ n, Near.Small S y (sys ⊤ (A n))) ∧
    (∀ y > 0, ∀ᶠ n in hyperfilter ℕ, Near.Small S y (sys ⊤ (A n))) ∧
    Tendsto (fun n => (sys ⊤ (A n) * B n, κ n)) (hyperfilter ℕ) (S.variety.pads z) := by
  obtain ⟨X, x, late⟩ := exists_absorbed S
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := ![B, B * X]) (Fin.forall_fin_two.2 ⟨b.even.over, b.even.over.mul x⟩)
  replace late := late (L.isPad (j := 0) b fun _ => p) ((mul_assoc L.O B X).symm ▸ L.absorbed 1)
  have (n : ℕ) : ∃ A, Near.Small S y (sys ⊤ A) ∧ (Near.Small S y (L.O n) → sys ⊤ A = (L.O n).fill S.const) := by
    by_cases s : Near.Small S y (L.O n)
    exacts [⟨_, small_fill s, fun _ => rfl⟩, ⟨⊥, small_one q.le, (absurd · s)⟩]
  choose A small eq using this
  have layer {y} (q : 0 < y) : ∀ᶠ n in hyperfilter ℕ, Near.Small S y (L.O n) := ((L.small y q).and L.box.even.over).mono fun n ⟨s, o⟩ =>
    L.eq n ▸ small_layer (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le (L.eq n ▸ o) (by simpa [L.eq] using! s.2)
  refine ⟨A, L.κ, small, fun _ p => ((layer q).and (layer p)).mono fun n h => eq n h.1 ▸ small_fill h.2, fun _ h => ?_⟩
  obtain ⟨t, ε, e, h⟩ := S.variety.eventually_pads.1 h
  refine mem_map.2 ?_
  filter_upwards [late.eventually (S.variety.pads_isPad t z e), layer q, L.box.even.over, b.even.over, (box_fill L.box).mul b ε e] with n pad s o v box
  rw [Set.mem_preimage, eq n s]
  refine h _ _ ⟨by simpa using! box, pad.pos, fun X m x l => ?_⟩
  have := Cut.hull_fill S.rich o.source (v.mul x).source 1 (mul_nonneg l pad.pos.le)
  rw [pow_one, pow_one, ← mul_rotate, ← mul_rotate (L.O n)] at this
  exact this ▸ pad.hull X m x l

variable (S) in
theorem eventually_isPad (p : 0 < z) (e : 0 < ε) (t) : ∀ᶠ y in 𝓝[<] z, ∀ᶠ P in S.variety.pads y, Descent.IsPad S t z ε P.1 P.2 := by
  obtain ⟨δ, d, d1, le⟩ : ∃ δ > 0, δ ≤ 1 ∧ 3 * δ ≤ ε := ⟨min 1 (ε / 3), by positivity, by grind⟩
  have near : ∀ᶠ y in 𝓝 z, 0 < y ∧ |y - z| ≤ δ ∧ ∀ q ∈ t, (1 - (y / z) ^ 2) * S.hull q.1 (fun _ => z) q.2 < δ :=
    (eventually_gt_nhds p).and (.and (Metric.closedBall_mem_nhds z d) ((eventually_all_finset _).2 fun q _ =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [p.ne'])))
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with y ⟨y0, near, small⟩ (lt : y < z)
  refine (S.variety.pads_isPad t y d).mono fun P h =>
    ⟨h.box.imp fun B b => ⟨(Descent.Rectangles.isBox_shift b.1 (fun _ => near) d1).mono le le, b.2⟩, h.pos, fun q m x l => ?_⟩
  have lower : S.hull .. ≤ S.hull .. := Descent.Image.hull_mono S.variety x y0 lt.le l
  have upper : S.hull q.1 (fun _ => z) q.2 ≤ (z / y) ^ 2 * S.hull q.1 (fun _ => y) q.2 := by
    simpa [sub_div, div_self y0.ne'] using Descent.Image.hull_add_le S.variety x y0 (sub_pos.2 lt) l
  rw [← inv_mul_le_iff₀ (by positivity), ← inv_pow, inv_div] at upper
  have := abs_le.1 (h.hull q m x l)
  simp only [GenericSurface.variety_hull, GenericSurface.variety_const] at this
  rw [abs_le]; constructor <;> linarith [small q m]

end RankTwoForms.Heights.Complete.Pads
