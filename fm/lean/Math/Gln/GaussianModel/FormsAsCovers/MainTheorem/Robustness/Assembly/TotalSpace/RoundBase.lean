import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.PolytopeRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.UncoveredBases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.VolumeHomogeneity

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes Covers
open Grand.Variety (emb late)
open Summit.Model (Effective)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c) {H : (convex P).Convex} {Z u A : P → ℝ}

theorem shift_fn {g} (m : g ∈ D.labels) (s) : X.self.fn ((D.shift m).ring s) = Diagonal.Seeds.twice (D.label g) (D.slow.self.fn s) :=
  (sub_eq_zero.1 ((map_sub (UltraPower.mk late) ..).symm.trans ((UltraPower.mk_eq_zero late).2 (tendsto_const_nhds.congr'
    (Nat.hyperfilter_le_atTop ((D.shift_ring m).mono fun _ e => (sub_eq_zero.2 (e s)).symm)))))).trans (UltraPower.map_mk ..).symm

theorem size_mem : D.footed.size ∈ D.bases := ⟨D.footed.comes_size, 1, one_pos, (one_smul ..).ge⟩

theorem eventually_deg : ∀ᶠ H in Summit.Fibres.polars P, ∀ j, D.π (c.Θ.Q D.χ j) ∈ Deg H ∧ D.hosts.Z.W j ∈ Deg H :=
  have mem {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  eventually_countable_forall.2 fun j => (mem (D.half.pull (D.hosts.convex j))).and (mem (D.hosts.Z.convex j))

theorem alike_large {Y : X.Over} {p Q Z : Deg H} {J 𝓣 𝓑 ε} {M : Bool → Y.Mod H} {R} : Cvx p → Cvx Z → 0 ≤ Z.1 → Alike p Q Z (fun e => nearIn (X := X) D.covered (e • Z.1)) J 𝓣 𝓑 ε M R →
    Alike p Q Z (fun e => nearIn (X := X) (.range (emb D.half.B.L (moved D.own X D.half.change).F)) (e • Z.1)) J 𝓣 𝓑 ε M R := alike_near D.near

theorem eventually_below : ∀ᶠ j in atTop, (∀ ⦃A⦄, IsConvex A → ∃ C > (0 : ℝ), D.half.Below A (C • D.π (c.Θ.Q D.χ j))) ∧
    ∀ ⦃U V⦄, D.total.AtMost (legs D.χ) U V → ∀ a > (0 : ℝ), D.half.Below (D.π U) (D.π V + a • D.π (c.Θ.Q D.χ j)) := (eventually_big D.shtukas c.Θ).mono fun _ ⟨_, z, big⟩ =>
  have mem := D.mem_cone (D.comes_legs.smul z)
  ⟨fun _ => D.half.exists_below D.toModel big mem le_rfl, fun _ _ l _ => D.half.below D.toModel big mem le_rfl l (legs_nonneg _) (D.mem_cone D.comes_legs)⟩

theorem exists_deg (a : IsConvex A) (z : IsConvex Z) : ∃ H : (convex P).Convex, A ∈ Deg H ∧ Z ∈ Deg H :=
  ((Summit.Fibres.polars_mem (Submodule.subset_span a)).and (Summit.Fibres.polars_mem (Submodule.subset_span z))).exists

variable {D}

section
variable (m : Z ∈ D.bases)
include m

theorem nonneg : 0 ≤ Z := let ⟨_, p, l⟩ := m.2; nonneg_of_smul_nonneg_of_pos_left (D.footed.size_nonneg.trans l) p

theorem eventually_le (h : D.footed.Comes u) : ∀ᶠ t : ℝ in atTop, u ≤ t • Z :=
  let ⟨⟨M, l⟩, a, _, k⟩ := And.intro h.exists_le m.2
  (eventually_ge_atTop (|M| * a)).mono fun _ i => l.trans ((smul_le_smul' (le_abs_self M) k (abs_nonneg M) D.footed.size_nonneg).trans
    ((mul_smul ..).ge.trans (smul_le_smul_of_nonneg_right i (nonneg m))))

theorem mem_under (h : D.footed.Comes u) : u ∈ under D.half Z :=
  ⟨D.mem_cone h, (tendsto_natCast_atTop_atTop.eventually (eventually_le m h)).exists.imp fun _ l => l.trans_eq (Nat.cast_smul_eq_nsmul ..)⟩

theorem negligible (X : Summit.Model P d) (h : D.footed.Comes u) : X.Negligible Z u :=
  let ⟨_, l⟩ := (eventually_le m h).exists; .of_le (nonneg m) (.of_nonneg (sub_nonneg.2 l))

theorem tendsto_deep {I : Type} {l : Filter I} {N : I → ℝ} (top : Tendsto N l atTop) {E : I → D.footed.map.base.cone} (e : ∀ i, E i = N i • Z) : Tendsto E l D.footed.map.base.deep :=
  tendsto_atTop.2 fun u => (top.eventually (eventually_le m (Diagonal.True.Footed.mem_cone.1 u.2).1)).mono fun i k => k.trans (e i).ge

theorem exists_small (cv : IsConvex A) : ∃ M > (0 : ℝ), ∀ j, A ≤ M • (D.hosts.Z.W j + Z) := by
  obtain ⟨⟨M, l⟩, a, k, one⟩ := And.intro (Divisors.exists_le cv) ((eventually_le m D.footed.comes_size).and (eventually_ge_atTop 1)).exists
  refine ⟨max M 1 * a, by positivity, fun j p => (le_of_abs_le (l p)).trans ((mul_le_mul (le_max_left M 1) ?_ (majorant_pos p).le (by positivity)).trans (mul_assoc ..).ge)⟩
  exact (D.majorant_le p).trans ((add_le_add ((D.wide j p).trans (le_mul_of_one_le_left (D.hosts.Z.nonneg j p) one)) (k p)).trans (mul_add ..).ge)

theorem deep (E) (h : E ∈ D.half.cone) : ∃ x ≥ (0 : ℝ), X.Effective (x • Z - E) :=
  let ⟨⟨_, z, k⟩, _, l, p⟩ := And.intro (D.effective E h) ((eventually_le m D.comes_box).and (eventually_ge_atTop 0)).exists
  ⟨_, mul_nonneg z p, k.mono (sub_le_sub_right ((smul_le_smul_of_nonneg_left l z).trans (mul_smul ..).ge) _)⟩

end

variable {Z : Deg H} (m : Z.1 ∈ D.bases)
include m

abbrev polarises : Polarises (2 * frank n - 2) X Z := ⟨D.fibration, D.dim.1, m.1.convex,
  let ⟨x, _, k⟩ := D.effective Z (D.mem_cone m.1); ⟨⌈x⌉₊, k.mono (sub_le_sub_right (smul_le_smul_of_nonneg_right (Nat.le_ceil x) D.fibration.Z_nonneg) _)⟩,
  ((eventually_gt_atTop 0).and (eventually_le m D.comes_box)).exists⟩

variable [NeZero d]

theorem hasOrder : Order X D.fibration.e Z := fun A cv => by
  obtain ⟨K, a, z⟩ := exists_deg cv m.1.convex
  obtain ⟨v, lim⟩ := (polarises (Z := ⟨_, z⟩) m).exists_limit (a := ⟨A, a⟩) cv
  obtain ⟨N, h⟩ := eventually_atTop.1 ((lim.eventually_le_const (lt_add_one v)).and (eventually_ge_atTop 1))
  have one := (h N le_rfl).2
  refine ⟨(v + 1) * N ^ D.fibration.e, fun T l => le_trans ?_ (((div_le_iff₀ (by positivity)).1 (h (N * T) (by nlinarith)).1).trans_eq (by ring))⟩
  exact Summit.Free.vol_mono (X := X) (Divisors.add_mem cv (Divisors.smul_mem (by positivity) m.1.convex)) (Divisors.add_mem cv (Divisors.smul_mem (by positivity) m.1.convex))
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by nlinarith) (nonneg m)))

theorem eventually_empty (cv : IsConvex A) {x : ℝ} (neg : x < 0) : ∀ᶠ N : ℝ in atTop, X.self.secs (A + (x * N) • Z.1) = ⊥ := by
  have r : IsConvex (A ⊔ X.first) := Divisors.sup_mem cv X.isConvex_first
  obtain ⟨K, a, z⟩ := exists_deg r m.1.convex
  have : NeZero D.fibration.e := ⟨D.dim.2⟩
  have pos := (polarises (Z := ⟨_, z⟩) m).vol_pos (a := ⟨_, a⟩) r le_sup_right
  refine (eventually_sections_eq_bot (X := X) (e := 0) (k := 2 * frank n - 2) (a := 0) (r := ⟨_, a⟩) (Z := ⟨_, z⟩) (b := 1) (by rw [zero_add]; exact D.dim.1) m.1.convex r (Divisors.unit_mem (zero_mem _)) (hasOrder m)
    (by simpa using hasOrder m) (D.dim.1.symm ▸ order_pull (π := id) (.refl X) (Divisors.add_mem r m.1.convex)) ⟨_, half_pos pos, ?_⟩ (.inr neg)).mono fun N e =>
      bot_unique ((Summit.Model.Over.IsCleared.sections_le_of_le (by simp)).trans e.le)
  exact Tendsto.eventually_const_le (half_lt_self pos) (by simpa using (polarises (Z := ⟨_, z⟩) m).tendsto (a := ⟨_, a⟩) r one_pos 0)

theorem eventually_grows (deg : ∀ j, D.π (c.Θ.Q D.χ j) ∈ Deg H) (first : X.first ∈ Deg H) : ∀ᶠ j in atTop, ∃ U, IsConvex U ∧ X.vol U < X.vol (U + D.π (c.Θ.Q D.χ j)) :=
  D.eventually_below.mono fun j h => by
  obtain ⟨C, z, l⟩ := h.1 X.isConvex_first
  have cv : Cvx (⟨_, deg j⟩ : Deg H) := D.half.pull (D.hosts.convex j)
  have c0 : Cvx (0 : Deg H) := Divisors.unit_mem (zero_mem _)
  have pos := ((polarises m).vol_pos (a := ⟨_, first⟩) X.isConvex_first le_rfl).trans_le ((polarises m).vol_mono (b := C • ⟨_, deg j⟩)
    (fun t p => let ⟨E, i, h⟩ := l t p; (deep m E i).imp fun _ => .imp_right fun k => (h.add k).mono (le_of_eq (by push_cast; module))) X.isConvex_first (cv.smul z.le))
  rw [(polarises m).vol_smul cv z] at pos
  have zero := eq_zero_of_mul_eq_self_left (one_lt_pow₀ one_lt_two (NeZero.ne _)).ne' (((polarises m).vol_smul c0 two_pos).symm.trans (congrArg _ (smul_zero _)))
  obtain ⟨N, lt, N0⟩ := ((((polarises m).tendsto c0 one_pos 0).eventually_lt ((polarises m).tendsto cv one_pos 0)
    (by simpa [zero] using pos_of_mul_pos_right pos (by positivity))).and (eventually_gt_atTop 0)).exists
  exact ⟨N • Z.1, Divisors.smul_mem N0.le m.1.convex, by simpa [add_comm] using (div_lt_div_iff_of_pos_right (by positivity)).1 lt⟩

end FormsAsCovers.Summit.Robustness.Whole.Data
