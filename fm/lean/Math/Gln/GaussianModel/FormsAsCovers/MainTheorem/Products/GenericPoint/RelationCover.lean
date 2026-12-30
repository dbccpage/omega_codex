import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.FiltrationPresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SpanImageApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.CoverFibres

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat.SingleSlice

open RamanujanBound Grand.Limit Filter Topology Finset Stage Flight
open scoped Steps

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W W' E : Lat.Stage F} {g e : Lat.Point} {η : ℝ}
  {c : Lat.Copy W W'} {κ : W'.Endo 0} {p r : Presented W}

omit [NeZero d] in
theorem exists_rest (k : c.IsCorner κ) : ∃ ν : W'.Endo 0, (∀ N, N ≤ κ.push N ⊔ ν.push ⊤) ∧ ∀ (p : Presented W) ⦃g⦄, Point.Pos g → Sits g ↓(ν.push ⊤) ↓(p.copy c).ker := by
  have zero n a : a + κ.shift n = a := by simp [k.1]
  let ν : W'.Endo 0 := { κ with u n := ⟨fun a b => ((W'.M n).act a b 1).hom - (κ.u n).app a b, fun a b a' b' x y z v => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, (κ.u n).comm x y]
    rw [zero] at x y; subst x y; simp⟩ }
  have app n a v : (ν.u n).app a a v = v - (κ.u n).app a a v := by simp [ν]
  refine ⟨ν, fun N n a v m => Submodule.mem_sup.2 ⟨_, (κ.u n).app_mem (zero n a) m, _, (ν.u n).app_mem (v := v) (zero n a) (by simp), by rw [app, add_sub_cancel]⟩, fun p g pos =>
    le_of_tendsto (tendsto_excess₂ ..) ((((F.near_deg g).near_add (p.u none).near).above (pos.add _)).isConvex.mono fun n b => ?_)⟩
  rw [term_eq, relLength_eq_zero_of_le, zero_div]
  have a := F.convex_deg g n
  refine ((ν.u n).map_apply (zero n _) _).trans_le (Submodule.map_le_iff_le_comap.2 fun v _ => (((c.endo (p.u none)).u n).comap_apply rfl _).ge ?_)
  have := congr($((c.app ((p.u none).u n) a b).trans ((c.level n).takes_hom _ a b rfl).left) v)
  rw [Submodule.mem_comap, app, map_sub, k.2 a]; exact Set.mem_of_eq_of_mem (sub_eq_zero.2 this) (zero_mem _)

theorem holds_ker (h : p.Has g) (k : c.IsCorner κ) : c.Holds g p.ker (p.copy c).ker :=
  (within_base (g := g + p.e none) (fun j => ⟨p.slow j, h.2 j⟩) k).1.pull (c.takes_endo _) h.1

structure Relates (r p : Presented W) (g : Lat.Point) (η : ℝ) : Prop where
  flat : r.e none = 0
  has : r.Has g
  le : ∃ A, IsImage g A ∧ ∀ t, Sits (g + t) ↓r.ker ↓A ∧ Sits (g + t) ↓A ↓p.ker
  ge : exc g ↓p.ker ↓r.ker ≤ η

theorem Relates.copy (h : Relates r p g η) (has : p.Has g) (c : Lat.Copy W W') : Relates (r.copy c) (p.copy c) g η := by
  have k := c.isCorner; have early : Early g 0 := ⟨rfl, has.1⟩
  obtain ⟨ν, split, rest⟩ := exists_rest k
  obtain ⟨_, image, le⟩ := h.le
  obtain ⟨s, all, -, rfl⟩ := image.present early (Scalar.one W).endo
  have x t := Copy.Tracks.principal ((holds_ker h.has k).add t); have y t := Copy.Tracks.principal ((holds_ker has k).add t)
  replace split N : ↓N ≤ c.corner.map ↓N ⊔ ↓(ν.push ⊤) := by rw [Endo.map_principal, ← principal_sup]; exact Steps.down_mono (split N)
  refine ⟨h.flat, h.has, ⟨(s.copy c).base ⊔ ν.push ⊤, .sup ⟨Fin s.k, inferInstance, fun i => ⟨_, c.endo (s.u (some i))⟩, fun _ => all _, (sup_univ_eq_iSup _).symm⟩ (early.image ν),
    fun t => ?_⟩, (excess_mono₂ (split _) le_rfl _).trans ((excess_sup_left_le ..).trans (add_le_of_le_of_nonpos ?_ (rest r has.1)))⟩
  · have w := within_base (all · |>.add t) k; have z := Copy.Tracks.principal w.1
    rw [principal_sup]
    exact ⟨((((x t).sits_of z k (le t).1).trans (z.sits k)).sup (.of_le le_rfl)).mono (split _) le_rfl,
      .sup_le (w.2.trans ((z.sits_of (y t) k (le t).2).trans ((y t).sits k))) (rest p (Point.Pos.add has.1 t))⟩
  · exact (add_zero g ▸ (y 0).excess_map_corner_eq (x 0) k).trans_le h.ge

set_option maxHeartbeats 400000 in
theorem exists_relates (full : F.IsFull) {m m'} {p : Presented ((E.pow m').pow m)} (has : p.Has g) (pos : 0 < η) :
    ∃ (D : Lat.Stage F) (c : Lat.Copy E D) (r : _), Relates r (p.copy ((c.pow m').pow m)) g η := by
  obtain ⟨D, c, e, π, slow, lt, size, inside⟩ := Products.Bridges.exists_image full (Steps.formula_ker has) (show 0 < η / 5 by positivity)
  have k := (c.isCorner.pow m').pow m; have holds := holds_ker has k
  have y t := Copy.Tracks.principal (holds.add t)
  obtain ⟨ν, split, rest⟩ := exists_rest k
  replace inside := inside le_rfl holds
  refine ⟨D, c, ?_⟩; generalize (c.corner.pow m').pow m = κ at k split inside
  let r : Presented ((D.pow m').pow m) := ⟨fun i : Option (Fin 1) => i.elim 0 fun _ => e, fun | none => κ | some _ => π, fun | none => rfl | some _ => slow⟩
  have eq : r.ker = κ.pull (π.push ⊤) := congrArg κ.pull (sup_const (α := Stage.Sub _) (univ_nonempty (α := Fin 1)) _)
  refine ⟨r, rfl, ⟨has.1, fun j i => lt_of_lt_of_le (b := g i) (by cases j; exacts [has.1 i, lt i]) le_self_add⟩,
    ⟨_, (Early.image ⟨slow, lt⟩ π).sup (Early.image ⟨rfl, has.1⟩ ν), fun t => ⟨.of_le (Steps.down_mono ((split _).trans (sup_le_sup_right (κ.gc_push.l_le eq.le) _))), ?_⟩⟩, ?_⟩
  · have gen : Sits (g + t) ↓(π.push ⊤) (span t ↓(π.push ⊤)) := by
      obtain ⟨o, z, rfl⟩ := Early.split ⟨slow, lt⟩
      have top {g} (z : Point.Pos g) := (Family.Def.top (𝒟 := ((D.pow m').pow m).plain) z).tame
      rw [← π.map_principal, ← π.map_span, Order.Ideal.principal_top, add_right_comm]
      exact (Steps.excess_le_gap₂ _ _ _).trans ((Steps.gap_map_le (top (z.add t)) ((top z).span z t) (z.add t) π).trans (gap_eq_zero.2 ⟨Stage.sits_top z t, .of_le le_top⟩).le)
    rw [principal_sup]; exact .sup_le ((gen.trans (inside.span t)).trans (((y t).sits k).mono (iSup_le fun z =>
      (z.endo.map_principal _).trans_le ((Steps.down_mono (z.push_le _)).trans (κ.map_principal _).ge)) le_rfl)) (rest p (Point.Pos.add has.1 t))
  have s := (y 0).size k; have i := inside.eq
  rw [add_zero, Endo.map_principal, Sub.size_principal, Sub.size_principal] at s
  rw [eq, ← Steps.IsSharp.exc (u := κ) (k.1.trans (by ext1; simp)), add_zero, excess_principal, sup_comm]; rw [excess_principal] at i; linarith

theorem exists_related (full : F.IsFull) {K : Rounding F.first} {K' : Rounding F.second} {f R} (S : Stairs (K.both K' E) g f R) (q) (o : ℕ → Lat.Point) (pos : 0 < η) :
    ∃ (D : Lat.Stage F) (c : Lat.Copy E D) (p : Presented (K.on (K'.on D))) (r : ℕ → Presented (K.on (K'.on D))), c.IsPrepared ∧
      (∀ n < R, Relates (r n) p (g - p.e none + o n) η) ∧ ∀ ⦃D'⦄ (c' : Lat.Copy D D'),
        Nonempty (((S.copy (c.both K K')).copy (c'.both K K')).Covered (p.copy ((c'.pow _).pow _)) q η) := by
  let s := (Iic (R + 3) ×ˢ Iic (2 * q) ×ˢ Iic (2 * q)).image fun x => Dir.fast.by (x.1 * f) + grid q x.2.1 x.2.2 0
  have corner {W : Lat.Stage F} {p : Presented W} (h : ∀ j, Early g (p.e j)) : g - p.e none + p.e none = g ∧ p.Has (g - p.e none) :=
    have eq i := tsub_add_cancel_of_le ((h none).2 i).le; ⟨funext eq, fun i => tsub_pos_of_lt ((h none).2 i), fun j i => ((h j).2 i).trans_eq (eq i).symm⟩
  have key N : ∃ (D : Lat.Stage F) (c : Lat.Copy E D) (p : Presented (K.on (K'.on D))), (c.IsPrepared ∧ (∀ j, Early g (p.e j)) ∧ ∀ t ∈ s, Plain t →
      Shows (K.both K' D) p (g + t) ((K.both K' D).span t ((c.both K K').map g S.A)) ((K.both K' D).span t ((c.both K K').map g S.Z)) (η / 2)) ∧
      ∀ n < N, ∃ r, Relates r p (g - p.e none + o n) η := by
    induction N with
    | zero => obtain ⟨D, c, p, h⟩ := exists_shows (hasCovers full K K') S.left S.right s (half_pos pos); exact ⟨D, c, p, h, nofun⟩
    | succ N ih =>
      obtain ⟨_, c, p, ⟨prep, early, shows⟩, old⟩ := ih
      obtain ⟨D, c', new⟩ := exists_relates full (Steps.has_add (corner early).2 (o N)) pos
      exact ⟨D, c.trans c', p.copy ((c'.pow _).pow _), ⟨prep.trans c', early, fun t m k =>
        (shows t m k).copy (c'.maps_both K K') ((Twin.step c c' S.left).spans k) ((Twin.step c c' S.right).spans k)⟩,
          Nat.forall_lt_succ_right.2 ⟨fun n l => (old n l).elim fun _ h => ⟨_, h.copy (Steps.has_add (corner early).2 _) _⟩, new⟩⟩
  obtain ⟨D, c, p, ⟨prep, early, h⟩, all⟩ := key R
  have : Nonempty (Presented (K.on (K'.on D))) := ⟨p⟩
  choose! r all using all
  obtain ⟨eq, has⟩ := corner early
  refine ⟨D, c, p, r, prep, all, fun D' c' => ⟨_, eq, has, fun n ln a la b lb => ?_⟩⟩
  have k := plain_row (n * f) q a b
  have twin {I} (i : (K.both K' E).Def g I) := (Twin.of (c'.both K K') ((c.both K K').isDef i)).spans k
  rw [← mul_div_cancel₀ η two_ne_zero]
  exact ((h _ (mem_image.2 ⟨(n, a, b), by simp [ln, la, lb], rfl⟩) k).copy (c'.maps_both K K') (twin S.left) (twin S.right)).near (K.isFine_both ..) (twin S.left).right
    (Family.span_mono _ _ ((S.copy (c.both K K')).copy (c'.both K K')).le) (Point.Pos.add has.1 _) ((add_right_comm ..).trans (congrArg (· + _) eq))

end FormsAsCovers.Summit.Products.Lat.SingleSlice
