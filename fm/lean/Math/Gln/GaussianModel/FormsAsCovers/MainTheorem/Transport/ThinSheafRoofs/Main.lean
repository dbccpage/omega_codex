import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolarisationMatching
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.GenericAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FineComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.RoofExistence

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport.Frame
open QuaternionForms (IsLat)
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels AreUniformlyThick)

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {a h : Deg H} {E : Y.Cx H}
  {D : Set (P → ℝ)} {w c B K : ℝ}

namespace Seeds
variable (m : Scales 1 E M) (am : IsAmple (Y.all.rich H) h)
include m am

theorem dim_le_size (i : Dom (Y.all.rich H) (K • h) a) : dim M a ≤ cost d K * size h E := by grw [m.dim_eq, one_mul, len_le_row, row_le am.nef i]

theorem loss_le_loss (i : Dom (Y.all.rich H) (K • h) a) (v s) : Model.Over.loss M a (a + v) s ≤ cost d K * loss h v (Y.all.of v s) E := by
  grw [Model.Over.loss_eq (m.3 _) (m.3 _), m.loss_eq, one_mul, isoError_le_lossAt, cost_lossAt_le_const_mul_loss am.nef i]

theorem isSlight (l : w ≤ 1) : IsSlight M (K • h) (w • h) (cost d K * size h E) (cost d K * ((1 + cost d 1) * thinAt h w E)) := by
  refine ⟨dim_le_size m am, ?_⟩
  rintro a _ g s i ⟨u, v⟩ rfl mem unit
  obtain ⟨z, p, q⟩ := Y.exists_central v
  have inj : Y.all.of (w • h - g) z ∈ injective Y H := ⟨_, _, p, q, rfl⟩
  exact (loss_le_loss m am i g s).trans <| mul_le_mul_of_nonneg_left ((loss_le_thin (U := injective Y H) ⟨_, _, mem, unit, rfl⟩ (Y.all.of_mem ..)).trans
    (thin_mono am.nef ((Dom.of_nef (h := w • h) v (by simpa)).of_le am.nef l) (Y.all.of_mem _ z) (fun _ k => ⟨mul_mem_injective inj k, mul_mem_injective k inj⟩)
      (add_sub_cancel ..) E)) (cost_twist_constant_pos ..).le

variable [∀ a, IsLat Y.C (M.obj a)]

theorem ready (f : IsFine D ((13 : ℝ) • h) E) (o : ∀ a, Dom (Y.all.rich H) ((13 : ℝ) • h) a → Model.Over.IsOver M a) :
    AreUniformlyThick tripleUltrafilter.toFilter (fun _ => M) ∧ IsExact (Y.all.rich H) h M := by
  refine ⟨?_, fun g k => ⟨k.axes, rfl, Same.left, fun a u v => isExactAt_of_defect u v fun a w =>
    (gap_eq k.axes m.3 a).1.trans (ENNReal.ofReal_eq_zero.2 (by simpa using (m.gap_le fun p l => (f.regular.irreg (w p l)).le).2))⟩⟩
  refine areThick (h := (13 / (d + 1) : ℝ) • h) (n := ⌈cost d 13 * size h E⌉₊) (am.smul (by positivity)) f.thick (fun _ => m) (fun _ => .refl) (fun _ => le_rfl)
    tendsto_const_nhds fun _ a i => ?_
  rw [smul_smul, mul_div_cancel₀ _ (by positivity)] at i
  obtain ⟨_, _, k⟩ := o a i
  obtain ⟨j, z, e⟩ := Model.IsEven.shrink (ρ := fun c => Model.Over.mul M a a (Y.const c)) k (GaussianFoundations.Laurent.UltraPower.mk_surjective _) (n := ⌈cost d 13 * size h E⌉₊)
    ((ENNReal.ofReal_toReal (m.3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((dim_le_size m am i).trans (Nat.le_ceil _))))
  exact ⟨by simp [f.regular.irreg i], j, (QuaternionForms.Rk.range_add_ker j).ge.trans (by simp [z]), fun c => (QuaternionForms.Rk.eq_zero (by
    rintro _ ⟨v, rfl⟩; exact sub_eq_zero.2 (e c v))).trans_le bot_le⟩

theorem Keeps.fine [NeZero d] (k : Keeps c M M') (f : IsFine D (K • h) E) (pos : ∀ Z ∈ D, 0 ≤ Z) (o : ∀ a, Dom (Y.all.rich H) (K • h) a → Model.Over.IsOver M a)
    (L : Rounding (Y'.all.axes H) {a | Dom (Y'.all.rich H) (B • h) a} M') (l : d + 1 ≤ B) (le : B ≤ K) : IsFine D h L.cx ∧ (∀ g, L.cx.obj.chi g = E.obj.chi g) ∧
    size h L.cx = size h E ∧ ∀ θ ∈ Set.Ioc 0 1, thinAt h (θ / 2) L.cx ≤ (d + 1) * (2 + slope d) * (thinAt h θ E + θ * size h E) := by
  have up {a} {x : ℝ} (i : Dom (Y.all.rich H) h a) (l : d + 1 ≤ x) : Dom (Y.all.rich H) (x • h) a := .of_le (x := 1) am.nef i.congr (le_trans (by simp) l)
  have row {n x} (i : n ∈ Finset.range (d + 1)) (l : (d : ℝ) + 1 ≤ x) := (dom_row am.nef i l (.zero (am.smul one_pos).nef)).1
  have len {a} (i : Dom (Y.all.rich H) (K • h) a) : Tests.Mods.row E a = dim M' a := by rw [k.dim, m.dim_eq, one_mul]; exact sub_eq_zero.1 (f.regular.irreg i)
  have same : size h L.cx = size h E := by
    rw [size_eq_sum, size_eq_sum]; exact Finset.sum_congr rfl fun n i => (L.row_eq (row i l)).trans (len (row i (l.trans le))).symm
  have thin θ (i : θ ∈ Set.Ioc 0 1) : thinAt h (θ / 2) L.cx ≤ (d + 1) * (2 + slope d) * (thinAt h θ E + θ * size h E) := by
    have t : 0 ≤ thinAt h θ E := thin_nonneg ..
    obtain ⟨δ, p, small⟩ := am.smul (half_pos i.1)
    refine (L.thinAt_le am l (half_pos i.1).le (by linarith [i.2]) t fun n j => k.kernels (o _ (row j (l.trans le))) p (am.smul (half_pos i.1)).nef <|
      Kernels.anti (v := θ • h) (fun s a b => (le_reach ?_).1) (m.3 _) (convex_congr small ?_)).trans ?_
    · grw [Model.Over.loss_eq (m.3 _) (m.3 _), m.loss_le j, one_mul]; exact loss_le_thin ⟨_, _, a, b, rfl⟩ (Y.all.of_mem ..)
    · change _ - δ • (convex P).polar H = _; module
    rw [same, mul_assoc _ (2 + _)]; gcongr _ * ?_; nlinarith [slope_pos d, mul_nonneg i.1.le (size_nonneg h E)]
  refine ⟨⟨L.regular fun _ i => up i l, (isThick_iff (Y := Y') am).2 ?_, (L.mono fun _ i => up i l).isOver (fun a i => k.isOver (o a (up i (l.trans le)))) fun Z z a i b j e => ?_⟩,
    DFunLike.congr_fun (polyFun_ext_range am (p := Grand.GradedComplexes.hilbert L.cx) (q := Grand.GradedComplexes.hilbert E) fun a i => (L.chi_eq (up i l)).trans ?_), same, thin⟩
  · have two : Tendsto (fun θ : ℝ => 2 * θ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    have := (((f.thick.tendsto am.nef).add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (size h E))).const_mul ((d + 1) * (2 + slope d))).comp two
    rw [zero_mul, add_zero, mul_zero] at this
    exact squeeze_zero' (.of_forall fun _ => thin_nonneg ..) ((two.eventually (Ioc_mem_nhdsGT one_pos)).mono fun θ i => by simpa using thin _ i) this
  · rw [k.reach (e ▸ le_add_of_nonneg_right (pos Z z)), m.reach_eq, f.lies.kills Z z a (up i (l.trans le)) b (up j (l.trans le)) e, mul_zero]
  have := abs_chi_le E a
  rw [f.regular.irreg (up i (l.trans le)), abs_nonpos_iff, sub_eq_zero] at this
  exact (k.dim a).trans ((m.dim_eq a).trans ((one_mul _).trans this.symm))

omit m in
set_option maxHeartbeats 600000 in
theorem IsGraph.exists_isRoof_of_thin [NeZero d] {n e j R J : ℕ} {f Z : Deg H} {q t η ω m : ℝ} {φ : X.E n} (p : Polar X n e w h f Z) {s : Pairs M (-t • p.h₀ + -(j • f)) R}
    (graph : IsGraph M s (scalar Y φ) J h η) (q1 : 1 ≤ q) (few : j ≤ q) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ports : R ≤ J) (slight : IsSlight M ((50 : ℝ) • (h + q • f)) (2 • j • f) m ω)
    (pos : 0 < η) (le : ω ≤ η) (L : Rounding (Y.all.axes H) {a | Dom (Y.all.rich H) ((25 * (d + 4) : ℝ) • (h + q • f)) a} M) :
    ∃ (O : _) (u : O ⟶ L.cx ⊞ L.cx), IsRoof h (j • f) (roofCostConstant d * (8 * η)) u := by
  obtain ⟨pow, fills, graph⟩ := graph
  have D (a b u : ℝ) {g} (e : a • h + b • p.h₀ + u • f = g) (l : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧ a + 2 * b ≤ 4 ∧ b + u ≤ 4 * q) : Dom (Y.all.rich H) ((4 : ℝ) • (h + q • f)) g :=
    (narrow p Y am.nef a b u e l).elim .of_nef
  have j0 := j.cast_nonneg (α := ℝ)
  have d0 := d.cast_nonneg (α := ℝ)
  have dg := D (g := j • f) 0 0 j (by module) (by and_intros <;> linarith)
  have da := D (g := t • p.h₀) 0 t 0 (by module) (by and_intros <;> linarith)
  have dh := D (g := h) 1 0 0 (by module) (by and_intros <;> linarith)
  have fn : f ∈ (Y.all.rich H).nef := fibre_convex p
  have wide {x y : ℝ} {g} (i : Dom (Y.all.rich H) (x • (h + q • f)) g) (l : x ≤ y) := i.of_le (add_mem am.nef ((Y.all.rich H).nef.smul_mem (zero_le_one.trans q1) fn)) l
  have one : j • f ∈ (Y.all.rich H).nef ∧ 2 • j • f - j • f ∈ (Y.all.rich H).nef := by rw [two_smul, add_sub_cancel_right, and_self]; exact nsmul_mem fn j
  have mem : 1 ∈ Y.all.sec ↑(j • f) := by simpa only [pow_zero] using pow 0 J.zero_le
  have start := wide (x := 8) (y := 50) (g := -t • p.h₀ + -(j • f)) (da.add dg).neg.congr (by norm_num)
  obtain ⟨seed⟩ := Pairs.seed (p := s) (b := h) (ξ := ⟨_, Subring.mem_center_iff.2 fun s => (commute_scalar Y φ s).symm⟩) pow ports fills
    (by rw [defect_eq] at graph; exact (sub_le_iff_le_add'.1 graph).trans (add_le_add (Rate.Seed.dim_mono le_top le_rfl) le_rfl))
    ((slight.thin start one (by abel) mem isUnit_one).trans le)
    ((slight.thin (g := 2 • j • f) start ⟨nsmul_mem one.1 2, by simp⟩ (by abel) (mul_one (scalar Y φ ^ J) ▸ sec_mul (pow _ le_rfl) mem) ((isUnit_scalar Y φ).pow J)).trans le)
    ((slight.thin (wide (x := 8) (dh.sub dg).congr (by norm_num)) one (by abel) mem isUnit_one).trans le) ((slight.thin (wide dh (by norm_num)) one rfl mem isUnit_one).trans le)
  refine seed.exists_isRoof_rounding L (by positivity) am (by convert (Y.all.rich H).nef.smul_mem t0 (x := p.h₀) p.convex using 1; module) (by simp) fun c i => ?_
  have := (((D (g := h - -t • p.h₀) 1 t 0 (by module) (by and_intros <;> linarith)).smul (x := d + 3) (by positivity)).trans (g := c - -t • p.h₀) i.congr).sub da
  exact ⟨wide (x := 4 * d + 16) this.congr (by linarith), wide (x := 4 * d + 20) (this.add dg).congr (by linarith)⟩

end Seeds

set_option maxHeartbeats 1000000 in
open Seeds in
theorem exists_hasRoofs (d : ℕ) [NeZero d] : ∃ K ≥ 1, ∀ η > 0, ∃ δ > 0, ∀ ⦃P : Type⦄ [Grand.Limit.Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → HasRoofs X K η δ := by
  have d0 := d.cast_nonneg (α := ℝ)
  have c0 := cost_twist_constant_pos d 50
  have c1 := cost_twist_constant_pos d 1
  have r0 := roofCostConstant_pos (r := d)
  obtain ⟨K, range, steep⟩ := exists_ge_ge (13 * (676 * 676 * ((d + 4) * 50)) : ℝ) ((d + 1) * (2 + slope d))
  refine ⟨K, by linarith, fun ε pos => ?_⟩
  obtain ⟨η, η0, small, fine⟩ : ∃ η > 0, η ≤ 1 / 4 ∧ η ≤ ε / (roofCostConstant d * 2880 * (d + 1) * cost d 50) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨η, η0, fun P _ X spare => ?_⟩
  have := spare.hard
  obtain ⟨θ, θ0, main⟩ := exists_graph (X := X) (c := 676 * 676) (by norm_num) η0 small
  obtain ⟨T, T0, large⟩ : ∃ T : ℕ, 0 < T ∧ 1 + cost d 1 ≤ θ * T := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop θ0).eventually_ge_atTop _)).exists
  refine ⟨T, T0, fun n e => ?_⟩
  obtain ⟨C, k, main⟩ := main n e fun m => (spare.spare n (e + 1) m 0).hasLimits
  obtain ⟨C', lt⟩ := exists_gt C
  refine ⟨C', by omega, fun H big ℓ two w h f Z p hw am z q hq Y D E sheaf m m0 size thin edge supports => ?_⟩
  obtain ⟨R, ports, few, main⟩ := main big ℓ two
  have sq : 2 ^ ℓ ^ C * 2 ^ ℓ ^ C ≤ 2 ^ ℓ ^ C' := by
    rw [← pow_add, ← mul_two]; exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ two).trans (Nat.pow_le_pow_right (by omega) lt))
  replace am : IsAmple (Y.all.rich H) h := am
  have fn : f ∈ (Y.all.rich H).nef := fibre_convex p
  have am' := am.add (nsmul_mem fn q)
  rw [← Nat.cast_smul_eq_nsmul ℝ q] at am' sheaf size thin edge ⊢
  obtain ⟨N, A, mult, off, odd⟩ := exists_moved (finite_rowsOf E)
  have scales : Scales 1 E A.module := ⟨zero_le_one, mult, length_obj_ne_top_of_isLat _⟩
  replace odd a i := odd a (sheaf.lies.rows i)
  have field a i := Model.Over.isOver_module (odd a i).1
  have up {a} (i : Dom (Y.all.rich H) ((13 : ℝ) • (676 * 676 : ℝ) • (d + 4 : ℝ) • (50 : ℝ) • (h + (q : ℝ) • f)) a) : Dom (Y.all.rich H) (K • (h + (q : ℝ) • f)) a :=
    .of_le am'.nef i.congr range
  obtain ⟨thick, ex⟩ := ready (D := D) scales (((am'.smul (by simp)).smul (by positivity)).smul (by simp)) ⟨fun _ i => sheaf.regular (up i), sheaf.thick,
    sheaf.lies.field.imp fun _ => .imp fun _ h a i => h a (up i), fun Z z a i b j => sheaf.lies.kills Z z a (up i) b (up j)⟩ fun a i => field a (up i)
  have slight := isSlight (K := 50) scales am' (inv_le_one_of_one_le₀ (one_le_pow₀ (n := ℓ) one_le_two))
  obtain ⟨Y', M, _, keeps, slight, t, ⟨t0, t1⟩, s, graph⟩ := main p (le_trans (mul_le_mul_of_nonneg_right (by linarith) p.nonneg.2.2.2) hw) am
    (Dom.mono (A := Y.all.rich H) z (by convert (Y.all.rich H).nef.smul_mem (sub_nonneg.2 (show K⁻¹ ≤ 20⁻¹ by gcongr; linarith)) am.nef using 1; module))
    _ ports q (mod_cast sq.trans hq) A off (fun a i => odd a (.of_le (x := 676 * 676 * ((d + 4) * 50)) am'.nef i.congr (by linarith))) thick ex (cost d 50 * m) (by positivity)
    ⟨fun i => (slight.1 i).trans (by gcongr), fun a b c d e => (slight.2 a b c d e).trans (by grw [thin, large]; exact le_of_eq (by field_simp))⟩
    fun a i => (le_reach ((loss_le_loss scales am' i Z 1).trans ((mul_le_mul_of_nonneg_left edge c0.le).trans_eq (mul_left_comm ..)))).1
  replace ex := keeps.exact ((am'.smul (by simp)).smul (by positivity)) (fun a i => field a (.of_le (x := 676 * 676 * ((d + 4) * 50)) am'.nef i.congr (by linarith))) ex
  obtain ⟨L⟩ := IsExact.rounding (M := M) (A := Y'.all.rich H) (h := (25 * (d + 4) : ℝ) • (h + (q : ℝ) • f)) (by
    rwa [show (2 : ℝ) • (25 * (d + 4) : ℝ) • (h + (q : ℝ) • f) = (d + 4 : ℝ) • (50 : ℝ) • (h + (q : ℝ) • f) by module]) (am'.smul (by positivity)) fun a _ => length_obj_ne_top_of_isLat M a
  obtain ⟨a, b, c, e⟩ := keeps.fine scales am' sheaf supports field L (by linarith) (by linarith)
  replace few := (Nat.mul_le_mul_left _ few).trans sq
  refine ⟨Y', L.cx, a, b, c, fun θ i => (e θ i).trans (mul_le_mul_of_nonneg_right steep (add_nonneg (thin_nonneg ..) (mul_nonneg i.1.le (size_nonneg ..)))), _, few, ?_⟩
  obtain ⟨O, u, roof⟩ := graph.exists_isRoof_of_thin (Y := Y') (q := q) am p (mod_cast Nat.one_le_two_pow.trans hq) (Nat.cast_le.2 (few.trans hq)) t0 t1 ports slight
    (by positivity) (by gcongr; linarith) L
  have le : roofCostConstant d * (8 * (360 * (d + 1) * (η * (cost d 50 * m)))) ≤ ε * m := by grw [fine]; exact le_of_eq (by field_simp; ring)
  exact ⟨O, u, roof.1.trans le, let ⟨T, k, γ, z, l⟩ := roof.2; ⟨T, k, γ, z, l.trans le⟩⟩

end FormsAsCovers.Summit.Transport
