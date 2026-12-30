import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.Main
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.CongruenceLevels

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Surface.Var Separation.Tubes
open scoped Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

instance : (thin 𝔾).NeBot := (fun _ => inferInstance : ∀ G, (thin G).NeBot) 𝔾
instance (U : Level 𝔾) : U.thin.NeBot := U.thin_neBot
instance : 𝓜.v.cells.NeBot := 
  have h {G : HaarGroup} {P} [MulAction G P] {S : Surface 𝓜.Fn G P} (v : S.Var) : v.cells.NeBot := inferInstance; h 𝓜.v

def tr : Action 𝔾 𝓜.Fn where
  toFun g := 𝓜.act (translation W g)
  one_apply X := by rw [map_one]; exact 𝓜.act.one_apply X
  mul_apply g h X := by rw [map_mul]; exact 𝓜.act.mul_apply ..
  continuous X := (𝓜.act.continuous X).comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _)

variable {𝓜} {X : 𝓜.Fn.Sub Unit} {ε : ℝ}

theorem tr_eq (g) (X : 𝓜.Fn.Sub Unit) : tr 𝓜 g X = 𝓜.v.act g X := act_translation ..

theorem tr_const (g) (c : 𝓜.v.const X) : tr 𝓜 g X = X := (tr_eq ..).trans (𝓜.v.act_const g c)

theorem tr_centre (g) (φ : centre W) (X : 𝓜.Fn.Sub Unit) : tr 𝓜 g (𝓜.act φ X) = 𝓜.act φ (tr 𝓜 g X) :=
  (𝓜.act.mul_apply ..).symm.trans ((commute_translation φ g).eq ▸ 𝓜.act.mul_apply ..)

theorem eventually_dist_tr (X : 𝓜.Fn.Sub Unit) (e : 0 < ε) : ∀ᶠ u in 𝓝 1, dist (tr 𝓜 u X) X ≤ ε :=
  ((tr 𝓜).continuous X).tendsto' 1 X ((tr 𝓜).one_apply X) (Metric.closedBall_mem_nhds X e)

variable (R : 𝓜.S.Laws)

def contactElements : Set (𝓜.Fn.Sub Unit) := 𝓜.v.slim R.V (9 * R.C)

structure Kernel where
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  ψ : Profile 𝔾
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T ψ
  ne_zero : ψ ≠ 0
  small : (tsupport ψ)⁻¹ * tsupport ψ ⊆ R.V

variable {R}

theorem frame_kernel_mem_slim {T ψ} (m : T ∈ 𝓜.v.frames) (f : R.Fits T ψ) : T.K 𝓜.v.pt ψ ∈ contactElements R := ⟨T, m, 1, ψ, f.small, f.wide, by rw [one_smul]⟩

theorem tr_mem_slim (h : X ∈ contactElements R) (g) : tr 𝓜 g X ∈ contactElements R := mapsTo_slim_translation 𝓜 g _ _ h

theorem mem_regular_of_mem_slim : X ∈ contactElements R → X ∈ 𝓜.v.regular := fun ⟨_, m, g, _, s, w, e⟩ => e ▸ regular_K_smul m (Surface.Laws.Fits.fits ⟨s, w⟩ m) g

variable (R) in
theorem thin_fits (T) : ∀ᶠ α in thin 𝔾, R.Fits T α := by
  filter_upwards [thin_support R.nhds, (tendsto_peak_thin.const_mul (9 * R.C)).eventually_le_const (by simpa using T.width_pos)] with α a b using ⟨a, b⟩

namespace Kernel
variable (k : Kernel R)

def B : 𝓜.Fn.Sub Unit := k.T.K 𝓜.v.pt k.ψ

def a : ℝ := k.T.unit * k.ψ.area

def O : Set 𝔾 := (tsupport k.ψ)⁻¹ * tsupport k.ψ

theorem pos : 0 < k.a := mul_pos k.T.unit_pos (area_pos.2 k.ne_zero)

theorem compact : IsCompact k.O := (IsCompact.inv k.ψ.hasCompactSupport).mul k.ψ.hasCompactSupport

theorem isSlim : k.B ∈ contactElements R := frame_kernel_mem_slim k.mem k.fits

theorem gap {𝒳 : Set (𝓜.Fn.Sub Unit)} (compact : IsCompact 𝒳) (s : 𝒳 ⊆ contactElements R) (e : 0 < ε) : ∃ c > 0, ∀ᶠ t in atTop,
    ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.v.IsPair t x y → ∀ θ > 0,
      excMod θ (x k.B) (y k.B) ≤ k.a / 2 → ∃ u ∈ k.O, ∀ X ∈ 𝒳, excMod (c * θ) (x (tr 𝓜 u X)) (y X) ≤ ε := by
  have r : 𝒳 ⊆ 𝓜.v.regular := fun _ i => mem_regular_of_mem_slim (s i)
  obtain ⟨N, sub, finite, cover⟩ := compact.finite_cover_balls (half_pos e)
  obtain ⟨c, pos, h⟩ := eventually_of_share k.mem k.fits (fun c f => ∃ u ∈ k.O, ∃ s ≥ c, ∀ X ∈ N, f s (𝓜.v.act u X) X ≤ ε / 2) fun p share _ l c f z h => by
    obtain ⟨u, i, touch⟩ := Pair.exists_touches k.mem k.fits k.ne_zero k.small share
    obtain ⟨s, a, q⟩ := ((finite.eventually_all.2 fun X j => (tendsto_excMod_zero (p.x (𝓜.v.act u X)) (p.y X)).eventually_lt_const
      ((excess_eq_zero₂.2 (touch.red_act_le le_rfl (s (sub j)))).trans_lt (half_pos e))).and self_mem_nhdsWithin).exists
    filter_upwards [z.eventually_le_const q, finite.eventually_all.2 fun X j =>
      (h s q _ (regular_act u (r (sub j))) _ (r (sub j))).eventually_le_const (a X j)] with t a b using ⟨u, i, s, a, b⟩
  refine ⟨c, pos, h.mono fun _ h L _ _ x y p θ q s => ?_⟩
  obtain ⟨u, i, s, l, h⟩ := h L x y p θ q s
  refine ⟨u, i, fun X a => ?_⟩
  obtain ⟨Y, b, d : exc X Y + exc Y X < ε / 2⟩ := Set.mem_iUnion₂.1 (cover a)
  rw [tr_eq]
  linarith [excMod_le_add (θ := c * θ) (x (𝓜.v.act u X)) (y X) (x (𝓜.v.act u Y)) (y Y), (p.left.act u).excess_value_le_of_regular (r a) (r (sub b)),
    p.right.excess_value_le_of_regular (r (sub b)) (r a), (excMod_mono _ _ (mul_le_mul_of_nonneg_right l q.le)).trans (h Y b)]

structure Diagonal (ε : ℝ) where
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  α : Profile 𝔾
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T α
  ne_zero : α ≠ 0
  sites : Disjoint T.sites k.T.sites
  (D Y : 𝓜.Fn.Sub Unit)
  const : 𝓜.v.const D
  le_space : D ≤ T.space
  le : D ≤ T.K 𝓜.v.pt α ⊔ Y
  on : On k.T.sites Y
  close : dist Y k.B ≤ ε
  generates : ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.v.IsValue x → 𝓜.v.Keeps t x →
    T.unit * α.area * (rk Y - 2 * ε) ≤ exc (red (x D)) (red (x (T.K 𝓜.v.pt α)))

theorem nonempty_diagonal (e : 0 < ε) : Nonempty (k.Diagonal ε) := by
  obtain ⟨η, pos, near, top⟩ := ((((k.T.tendsto_K_lower 𝓜.v.pt k.ψ).eventually (Metric.closedBall_mem_nhds _ e))).and
    (eventually_le_nhds (peak_pos.2 k.ne_zero))).exists_gt
  have sixth : 0 < η / 6 := by positivity
  obtain ⟨⟨T, α⟩, c, i, s, flat, thin⟩ := ((𝓜.v.isCell (9 * R.C * k.ψ.peak) k.T.countable).and (𝓜.v.cells_thin
    ((Contact.lower_inside (δ := η / 2) (η := η) k.ψ (by positivity) (by linarith)).inGraphs.and
      ((thin_support R.nhds).and ((thin_support (Contact.eventually_le_right k.ψ sixth)).and (thin_le sixth)))))).exists
  have f : R.Fits T k.ψ := ⟨k.fits.small, c.wide⟩
  have low : α.peak ≤ k.ψ.peak := (peak_le.2 thin).trans (by linarith)
  have const := 𝓜.v.const_D c.mem k.mem c.off.symm ((f.lower (η / 2)).fits c.mem) ((k.fits.lower _).fits k.mem)
  refine ⟨T, α, c.mem, f.of_peak s low, c.ne, c.off.symm, _, _, const, T.D_le_left .., (T.D_le_box _ _ i).trans (sup_le_sup inf_le_left inf_le_right),
    k.T.on_K .., near, ?_⟩
  obtain ⟨-, h⟩ := eventually_of_exact (v := 𝓜.v)
    (fun _ f => T.unit * α.area * (rk (k.T.K 𝓜.v.pt (k.ψ.lower η)) - 2 * ε) ≤ f 1 (T.D k.T (k.ψ.lower (η / 2))) (T.K 𝓜.v.pt α)) fun p l _ _ _ h => by
      refine (h 1 one_pos _ (.inl const) _ c.regular).eventually_const_le (lt_of_lt_of_le ?_ (red_le_excMod ..))
      have z : 𝓜.v.IsExact fun X => red (p.y X) := ⟨p.right.point red, fun a b => p.const a ▸ p.const b ▸ p.le_rk a b⟩
      rw [p.const const]
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (mul_pos T.unit_pos (area_pos.2 c.ne))) (z.le_excess_diagonal_value c.mem k.mem c.off.symm f k.fits s low
        (lower_le_self k.ψ _) fun u x w y => by rw [Contact.lower_eq (by positivity) y]; linarith [flat x w, thin u])
      linarith [(abs_le.1 ((abs_rk_sub_le ..).trans (Metric.mem_closedBall.1 near))).2]
  exact h.mono fun _ h L _ _ x a b => ge_of_tendsto (tendsto_excMod_zero ..) <| eventually_nhdsWithin_of_forall fun θ q => by
    simpa using h L x x ⟨a, a, fun _ => rfl, b⟩ θ q

end Kernel

variable (R) in
theorem exists_kernel {U : Set 𝔾} (u : U ∈ 𝓝 1) (w : Profile 𝔾 → ℝ) :
    ∃ k : Kernel R, tsupport k.ψ ⊆ U ∧ k.O ⊆ U ∧ w k.ψ ≤ k.T.width ∧ ∃ O, 𝓜.Tubes k.B k.a O := by
  obtain ⟨V, v, tubes⟩ := Model.hasTubes (Surface.Ideals.hasContacts ⟨_, mem_of_superset R.nhds R.inner, _, R.ideals⟩ 𝓜.v)
  obtain ⟨A, a, mul⟩ := exists_nhds_one_split (inter_mem u R.nhds)
  obtain ⟨C, sub, o, one⟩ := mem_nhds_iff.1 (inter_mem (inter_mem a (inv_mem_nhds_one _ a)) (inter_mem v (inter_mem u R.nhds)))
  obtain ⟨N, n, l⟩ := G.exists_level_subset (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) (o.mem_nhds one))
  have real := G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds (G.eventually_level n)
  rw [map_one] at real
  obtain ⟨ψ, z, fix, s, t⟩ := ((G.toLevel N n).thin_ne_zero.and ((G.toLevel N n).thin_fixes.and
    (((G.toLevel N n).thin_support (o.mem_nhdsSet.2 (Set.image_subset_iff.2 l))).and ((G.toLevel N n).thin_support ((G.toLevel N n).mul_mem_nhdsSet real))))).exists
  obtain ⟨w', h⟩ := tubes N n ψ z (fun _ m => (sub (s m)).2.1) (fun u m => fix _ ⟨u, m, rfl⟩) fun g m => by
    obtain ⟨_, ⟨g, i, rfl⟩, _, ⟨u, j, rfl⟩, rfl⟩ := t m
    exact ⟨G.realPart g, _, mul_mem i j, by simp [mul_assoc]⟩
  obtain ⟨⟨T, _⟩, c⟩ := (𝓜.v.isCell (w ψ ⊔ w' ⊔ 9 * R.C * ψ.peak) Set.countable_empty).exists
  have wide := c.wide
  simp only [sup_le_iff] at wide
  have small : (tsupport ψ)⁻¹ * tsupport ψ ⊆ U ∩ R.V := Set.mul_subset_iff.2 fun x a y b => mul x (by simpa using (sub (s a)).1.2) y (sub (s b)).1.1
  exact ⟨⟨T, ψ, c.mem, ⟨fun _ m => (sub (s m)).2.2.2, wide.2⟩, z, fun _ m => (small m).2⟩, fun _ m => (sub (s m)).2.2.1, fun _ m => (small m).1, wide.1.1,
    (h T (𝓜.v.subset c.mem) wide.1.2).imp fun _ => And.right⟩

end SteinbergRankThree.Gauss.Count
