import Gln.GaussianModel.Foundations.Moduli.Tripod.TruncatedProduct
import Gln.GaussianModel.Foundations.Moduli.Tripod.Ranks
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Main
import Gln.GaussianModel.Foundations.Lines.Graph.Main

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Set Topology Galois
open Filter hiding map_inf map_sup map_top map_bot map_iSup
open Lines (Flags Space IsFlag Homogeneous)
open ENNReal (ofReal_le_ofReal_iff ofReal_le_ofReal)
open Lines.Space.Sub (isExcess)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} {T t s a c : ℝ} {k : ℕ} {F : Finset A.space.I} {F' : Finset A'.space.I}
  {L : ℝ → (A.space.tens A'.space).Sub} {Y Z : (A.space.tens A'.space).Sub}
local notation "R" => Flags.total (Flags.deg A) (Flags.deg A')
local notation "X" => Flags.total (Flags.x A) (Flags.x A')
local notation "M" => Flags.total (Flags.m A) (Flags.m A')

variable (A A') in
def area (r : ℝ) : ENNReal := .ofReal (A.unit * A'.unit * r)

variable (A A') in
structure Facts : Prop where
  compl_x (t : ℝ) : IsCompl (R t) (X t)
  compl_m (t : ℝ) : IsCompl (R t) (M t)
  rank (t : ℝ) : (R t).rank = area A A' (tri t)
  le (t : ℝ) : R t ≤ (A.deg t).tens (A'.deg t)
  union : ⨆ t, R t = ⊤
  mono : Monotone R
  box {L : ℝ → (A.space.tens A'.space).Sub} : Flags.Box L A.m A'.m ↔ ∀ c, L c ≤ M c
  graph : (∀ c s t, 0 < c → 0 ≤ s → s < t → area A A' ((t ^ 2 - s ^ 2) / 2) ≤ (R (c + t) ⊓ X (c + s) ⊓ M c).rank) → A.HasGraph A'

theorem facts (h : A.IsTripod) (h' : A'.IsTripod) : Facts A A' := by
  have := h.nontrivial; have := h'.nontrivial; have n : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨U, u⟩ := h.exists_models ![A.space, A'.space] 0 rfl; obtain ⟨V, v⟩ := h'.exists_models ![A.space, A'.space] 1 rfl
  have r (t) : Lines.total U.deg V.deg t = u.pair v n (R t) := by rw [Lines.Model.Chart.pair_total, u.deg, v.deg]
  have x (t) : Lines.total U.x V.x t = u.pair v n (X t) := by rw [Lines.Model.Chart.pair_total, u.x, v.x]
  have m (t) : Lines.total U.m V.m t = u.pair v n (M t) := by rw [Lines.Model.Chart.pair_total, u.m, v.m]
  have co {Y Z} (k : IsCompl (u.pair v n Y) (u.pair v n Z)) : IsCompl Y Z :=
    .of_eq ((u.pair v n).inj.1 (by rw [map_inf, k.inf_eq_bot, map_bot])) ((u.pair v n).inj.1 (by rw [map_sup, k.sup_eq_top, map_top]))
  have rank (t) : (R t).rank = area A A' (tri t) := by rw [← (u.pair v n).rank_eq, ← r, U.rank_total V.1 n, u.unit, v.unit]; rfl
  refine ⟨fun t => co (r t ▸ x t ▸ U.isCompl_total V.1 n t), fun t => co (r t ▸ m t ▸ U.flip.isCompl_total V.flip.1 n t), rank,
    fun t => (u.pair v n).le_iff.1 ?_, (u.pair v n).inj.1 ?_, fun _ _ l => iSup_mono fun _ => Space.Sub.tens_mono le_rfl (h'.mono (by simpa)),
    fun {L} => ?_, fun k => (u.hasGraph_iff v n).1 ⟨_, U.isGraph_of_strips V n fun c s t p q l => ?_⟩⟩
  · rw [← r]; simpa [u.deg, v.deg] using U.total_deg_le V.1 t
  · simpa only [map_iSup, map_top, r] using U.iSup_total_deg V.1
  · rw [← Lines.Model.Chart.box_iff (Lines.Model.leg _ 0 u.space) (Lines.Model.leg _ 1 v.space) n, ← u.m, ← v.m]
    refine (U.flip.box_iff V.flip.1 n).trans ?_; change (∀ c, _ ≤ Lines.total U.m V.m c) ↔ _; simp only [m]
    exact forall_congr' fun c => (u.pair v n).le_iff
  rw [U.rk_strip V.1 n q l.le, u.unit, v.unit, inf_comm, Lines.Graded.strip, r, x, m, ← map_inf, ← map_inf, Lines.rk, Lines.Model.Chart.rank_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Space.Sub.rank_mono (inf_le_left.trans inf_le_left)).trans (rank _).le))).1 (k c s t p q l)

theorem le_of_widths {x y : ℝ} (C : ℝ) (h : ∀ k : ℕ, 0 < k → x ≤ y + C * (k : ℝ)⁻¹) : x ≤ y := by
  simpa using ge_of_tendsto (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).const_add y) ((eventually_gt_atTop 0).mono h)

theorem excess_split {U V} (h : IsCompl U V) : Y.excess V = Y.excess (Y ⊓ U ⊔ Y ⊓ V) + (Y ⊓ U).rank := by
  rw [← isExcess.inf_right, isExcess.add (sup_le (a := Y ⊓ U) inf_le_left inf_le_left) le_sup_right, isExcess.sup_left, ← isExcess.inf_right (Y ⊓ U),
    ← inf_inf_distrib_left, h.inf_eq_bot, inf_bot_eq]; rfl

section
variable (h : A.IsTripod) (h' : A'.IsTripod)
include h h'

theorem area_mono (l : s ≤ t) : area A A' s ≤ area A A' t := ofReal_le_ofReal (mul_le_mul_of_nonneg_left l (mul_pos h.unit_pos h'.unit_pos).le)

theorem area_le (p : 0 ≤ t) : area A A' s ≤ area A A' t ↔ s ≤ t :=
  have u := mul_pos h.unit_pos h'.unit_pos; (ofReal_le_ofReal_iff (by positivity)).trans (mul_le_mul_iff_right₀ u)

theorem graph_ranks (g : A.IsGraph A' L) (p : 0 ≤ c) (t) : (L c ⊓ R t).rank = area A A' (tri (t - c)) ∧ (L c).excess (X t) = area A A' (tri (t - c)) := by
  have f := facts h h'; rw [excess_split (f.compl_x t)]
  obtain rfl | p := p.eq_or_lt
  · simp [g.flag.top, f.rank, (f.compl_x t).sup_eq_top, isExcess.of_le]
  · rw [isExcess.of_le (g.homogeneous p t), zero_add, and_self]; exact g.density t p

theorem lemma31 (flag : IsFlag L) : A.IsStraightGraph A' L ↔ ∀ c ≥ 0, ∀ t,
    area A A' (tri (t - c)) ≤ (L c ⊓ R t).rank ∧ max ((L c).excess (X t)) ((L c).excess (M t)) ≤ area A A' (tri (t - c)) := by
  have f := facts h h'; simp only [max_le_iff]
  refine ⟨fun g c p t => ?_, fun k => ?_⟩
  · obtain ⟨a, b⟩ := graph_ranks h h' g.1 p t
    refine ⟨a.ge, b.le, ?_⟩; rw [excess_split (f.compl_m t), a, isExcess.of_le, zero_add]
    obtain rfl | p := p.eq_or_lt
    exacts [by simp [flag.top, (f.compl_m t).sup_eq_top], g.straight p t]
  have key {Y U V : (A.space.tens A'.space).Sub} {r} (i : IsCompl U V) (a : area A A' r ≤ (Y ⊓ U).rank) (b : Y.excess V ≤ area A A' r) :
      (Y ⊓ U).rank = area A A' r ∧ Y ≤ Y ⊓ U ⊔ Y ⊓ V := by
    rw [excess_split i] at b; have e := (le_add_self.trans b).antisymm a
    exact ⟨e, isExcess.eq_zero.1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right (e.trans_ne ENNReal.ofReal_ne_top) (b.trans (by simp [e]))))⟩
  have x {c} (p : 0 < c) (t) := key (f.compl_x t) (k c p.le t).1 (k c p.le t).2.1
  refine ⟨⟨flag, fun p t => (x p t).2, fun t p => (x p t).1, f.box.2 fun c => ?_⟩, fun p t => (key (f.compl_m t) (k _ p.le t).1 (k _ p.le t).2.2).2⟩
  rcases le_total c 0 with p | p
  · exact le_iSup_of_le 0 (by simp [h.flag_m.top, h'.flag_m.top p])
  · exact isExcess.eq_zero.1 (by simpa [area] using (k c p c).2.2)

end

namespace View
variable (w : View T k F F')

theorem excess_R (l : t ≤ 1) (y : Y ≤ R (T * t)) (Z) : Y.excess Z = area A A' (T ^ 2 * exc (w.ind Y) (w.ind Z)) := by
  have f := facts w.a w.a'
  rw [area, ← w.excess_eq, inf_eq_right.2 (y.trans ((f.mono (mul_le_of_le_one_right w.u.pos.le l)).trans (f.le T)))]

theorem rank_R (l : t ≤ 1) (y : Y ≤ R (T * t)) : Y.rank = area A A' (T ^ 2 * rk (w.ind Y)) := by
  rw [Space.Sub.rank_eq, w.excess_R l y, w.ind_bot, excess_bot₂]

theorem excess_ind_le_triangle_add {V} (l : Y.excess Z ≤ area A A' (tri (T * t - T * c))) (v : w.ind Z ≤ V) : exc (w.ind Y) V ≤ tri (t - c) + (k : ℝ)⁻¹ ^ 2 := by
  have := (area_le w.a w.a' (tri_nonneg _)).1 ((w.excess_eq Y Z).ge.trans ((isExcess.mono inf_le_right le_rfl).trans l))
  grw [← v, le_of_mul_le_mul_left (this.trans (w.u.tri_mul t c).le) (pow_pos w.u.pos 2)]; simp

theorem isHalf (g : A.IsGraph A' L) (m : c ∈ Icc 0 1) : w.P.IsHalf k (w.ind (L (T * c))) c := by
  have r := graph_ranks w.a w.a' g (mul_nonneg w.u.pos.le m.1)
  refine ⟨w.u.k_pos, mesh.le, m, fun {t} u => ?_, fun u => w.excess_ind_le_triangle_add (r _).2.le (w.ind_X u).1, ?_⟩
  · have := (area_le w.a w.a' (mul_nonneg (sq_nonneg T) (rk_nonneg _))).1 ((r _).1.ge.trans (w.rank_R u.2 inf_le_right).le)
    grw [← (w.ind_R u).1, ← w.ind_inf, le_of_mul_le_mul_left ((w.u.tri_mul t c).ge.trans this) (pow_pos w.u.pos 2)]; simp
  · simpa using w.excess_ind_le_triangle_add (t := c) (c := c) ((isExcess.of_le ((facts w.a w.a').box.1 g.box _)).trans_le bot_le) (w.ind_M m).1

theorem isStep (g : A.IsStraightGraph A' L) (m : c ∈ Icc 0 1) : w.P.IsStep k (w.ind (L (T * c))) c :=
  have i := w.isHalf g.1 m
  ⟨i.pos, i.fine, m, fun u => ⟨i.low u, i.x u,
    w.excess_ind_le_triangle_add (le_of_max_le_right ((lemma31 w.a w.a' g.flag).1 g _ (mul_nonneg w.u.pos.le m.1) _).2) (w.ind_M u).1⟩⟩

theorem meet (u : a ∈ Icc 0 1) (v : c ∈ Icc 0 1) {r} (p : 0 ≤ r) (e : (R T ⊓ X (T * a) ⊓ M (T * c)).rank = area A A' (T ^ 2 * r)) :
    r ≤ rk (w.P.R 1 ⊓ w.P.X a ⊓ w.P.M c) ∧ rk (w.P.R 1 ⊓ w.P.X a ⊓ w.P.M c) ≤ r + 6 * (k : ℝ)⁻¹ := by
  obtain ⟨x, y⟩ := w.ind_R (t := 1) (by simp); rw [mul_one] at x y; have q := pow_pos w.u.pos 2
  rw [w.rank_R le_rfl (by simp [inf_assoc]), w.ind_inf, w.ind_inf] at e
  rw [← mul_left_cancel₀ q.ne' (((area_le w.a w.a' (by positivity)).1 e.le).antisymm ((area_le w.a w.a' (mul_nonneg q.le (by simp))).1 e.ge))]
  refine ⟨by grw [x, (w.ind_X u).1, (w.ind_M v).1], (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ?_)⟩
  grw [excess_inf_inf, excess_inf_inf, y, (w.ind_X u).2, (w.ind_M v).2, Leg.sq_le]; linarith

end View

variable (A A') in
def Test : Prop := ∀ t a c, a ≤ t → c ≤ t → t ≤ a + c → (R t ⊓ X a ⊓ M c).rank = area A A' ((t - a) * (t - c))

variable (A A' T c) in
def HasStep : Prop := ∀ k > 0, ∃ (F : Finset A.space.I) (F' : Finset A'.space.I) (w : View T k F F') (G : _), ∀ t ∈ Icc 0 1, w.P.Fits (2 * (k : ℝ)⁻¹) G c t

variable (h : A.IsTripod) (h' : A'.IsTripod)
include h h'

theorem exists_meet (p : 0 < T) (a c) : ∃ r, 0 ≤ r ∧ (R T ⊓ X a ⊓ M c).rank = area A A' (T ^ 2 * r) :=
  let ⟨_, w⟩ := (eventually_view h h' p one_pos).exists; ⟨_, rk_nonneg _, w.rank_R le_rfl (by simp [inf_assoc])⟩

theorem le_meet (p : 0 < T) (u : a ∈ Icc 0 T) (v : c ∈ Icc 0 T) (H : HasStep A A' T (s / T)) :
    area A A' (tri (T - s) - tri (a - s) - tri (c - s)) ≤ (R T ⊓ X a ⊓ M c).rank := by
  obtain ⟨r, z, e⟩ := exists_meet h h' p a c; have m {a} (u : a ∈ Icc 0 T) : a / T ∈ Icc 0 1 := unitInterval.div_mem u.1 p.le u.2
  refine e ▸ area_mono h h' (le_of_widths (T ^ 2 * 12) fun k q => ?_); obtain ⟨F, F', w, G, f⟩ := H k q
  have x := (w.meet (m u) (m v) z (by simpa only [mul_div_cancel₀ _ p.ne'])).2; have y := excess_inf_le₂ (G ⊓ w.P.R 1) (w.P.X (a / T)) (w.P.M (c / T))
  have k (a) : tri (a - s) = T ^ 2 * tri (a / T - s / T) := by rw [← w.u.tri_mul, mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ p.ne', tri]
  rw [k, k, k, div_self p.ne']; rw [excess_eq_rank_sub_rank_inf₂, ← inf_assoc] at y
  linear_combination T ^ 2 * (x + y + (f 1 (by simp)).low + (excess_mono₃ (inf_le_left (b := w.P.R 1)) le_rfl).trans (f _ (m u)).x +
    (excess_mono₃ (inf_le_left (b := w.P.R 1)) le_rfl).trans (f _ (m v)).m +
    rk_mono (inf_le_inf_right (w.P.M (c / T)) (inf_le_inf_right (w.P.X (a / T)) (inf_le_right : G ⊓ w.P.R 1 ≤ _))))

theorem test_of_steps (H : ∀ T > 0, ∀ k > 0, ∃ (F : Finset A.space.I) (F' : Finset A'.space.I) (w : View T k F F'), ∀ c ∈ Icc 0 1, ∃ G, w.P.IsStep k G c) :
    Test A A' := fun t a c x y l => by
  obtain rfl | p : 0 = t ∨ 0 < t := eq_or_lt_of_le (by linarith)
  · obtain rfl : a = 0 := by linarith
    simpa [area] using (Space.Sub.rank_mono (inf_le_left.trans inf_le_left : R 0 ⊓ X 0 ⊓ M c ≤ _)).trans ((facts h h').rank 0).le
  have m {a} (u : 0 ≤ a) (v : a ≤ t) : a / t ∈ Icc 0 1 := unitInterval.div_mem u p.le v
  refine le_antisymm ?_ (le_trans (area_mono h h' ?_) (le_meet (s := a + c - t) h h' p ⟨by linarith, x⟩ ⟨by linarith, y⟩ fun k q => ?_))
  · obtain ⟨r, z, e⟩ := exists_meet h h' p a c; have u := m (by linarith) x; have v := m (by linarith) y
    have : r ≤ (1 - a / t) * max (1 - c / t) 0 := le_of_widths 3 fun k q => by
      obtain ⟨_, w⟩ := (eventually_view h h' p q).exists
      linarith [(w.meet u v z (by simpa only [mul_div_cancel₀ _ p.ne'])).1, w.P.rank_band_le₂ le_rfl u (c / t), mesh (k := k), Leg.sq_le (n := k)]
    exact e ▸ area_mono h h' (by grw [this, max_eq_left (sub_nonneg.2 v.2)]; field_simp; rfl)
  · rw [tri_of_nonneg, tri_of_nonneg, tri_of_nonneg] <;> linarith
  obtain ⟨F, F', w, g⟩ := H t p k q; obtain ⟨G, g⟩ := g _ (m (a := a + c - t) (by linarith) (by linarith))
  exact ⟨F, F', w, G, fun _ m => (g.fits m).mono (by linarith [Leg.sq_le (n := k), sq_nonneg (k : ℝ)⁻¹])⟩

theorem hasGraph_of_test (H : Test A A') : A.HasGraph A' := (facts h h').graph fun c s t p q l => by
  rcases le_total (c + t) (c + s + c) with u | u
  · rw [H _ _ _ (by linarith) (by linarith) u]; exact area_mono h h' (by nlinarith)
  have r : 0 < c + t := by linarith
  refine le_trans (area_mono h h' ?_) (le_meet (s := 0) h h' r ⟨by linarith, by linarith⟩ ⟨p.le, by linarith⟩ fun k q => ?_)
  · rw [tri_of_nonneg, tri_of_nonneg, tri_of_nonneg] <;> nlinarith
  obtain ⟨_, w⟩ := (eventually_view h h' r q).exists; have e := mesh (k := k); have b := Leg.sq_le (n := k); have z := sq_nonneg (k : ℝ)⁻¹
  have top := (abs_le.1 (w.P.abs_rk_inf (w.P.U.scale_A.near 1 (by simp)) (w.P.V.scale_A.near 1 (by simp)) (by simp))).2
  rw [Leg.A_one, Leg.A_one, show w.P.l ⊤ = ⊤ from w.P.l.map_top', show w.P.r ⊤ = ⊤ from w.P.r.map_top', inf_idem] at top
  refine ⟨_, _, w, ⊤, fun t m => ⟨?_, ?_, ?_⟩⟩ <;> simp only [zero_div, sub_zero, top_inf_eq, excess_of_ge₂ le_top] <;>
    linarith [w.P.le_rk_R m.2, w.P.swap.sub_tri_le_rk m fun _ _ => w.P.le_X .., w.P.sub_tri_le_rk (Y := w.P.M t) m fun _ _ => w.P.swap.le_X ..]

theorem close_of_graph (g : A.IsStraightGraph A' L) {ε} (p : 0 < ε) : ∀ᶠ F in atTop ×ˢ atTop, (truncate A F.1).Close ε (truncate A' F.2) := by
  replace p := inv_pos.2 p; obtain ⟨k, q, l⟩ := exists_width p 1
  filter_upwards [eventually_view h h' p q] with F w
  rw [← close_half h h', ← inv_inv ε]
  exact w.u.close w.v (G := fun c => w.ind (L (ε⁻¹ * c))) (fun _ _ l => w.ind_mono (g.flag.anti (by gcongr)))
    (fun c m t m' => ((w.isStep g (grid_mem m)).fits (grid_mem m')).mono (Leg.sq_le.trans (one_mul _).ge)) l

theorem graph_of_close (H : ∀ ε > 0, ∃ᶠ F in atTop ×ˢ atTop, (truncate A F.1).Close ε (truncate A' F.2)) : ∃ L, A.IsStraightGraph A' L := by
  have steps (T) (p : 0 < T) (k) (q : 0 < k) : ∃ (F : Finset A.space.I) (F' : Finset A'.space.I) (w : View T k F F'), ∀ c ∈ Icc 0 1, ∃ G, w.P.IsStep k G c := by
    obtain ⟨F, c, w⟩ := ((H _ (tolerance_pos₂ p q)).and_eventually (eventually_view h h' p q)).exists
    obtain ⟨G, g⟩ := ((close_half h h').2 c).exists_graph ⟨_, w.u.sites, w.v.sites⟩
    exact ⟨_, _, w, fun c m => ⟨_, w.u.isStep w.v g m⟩⟩
  obtain ⟨L, g⟩ := hasGraph_of_test h h' (test_of_steps h h' steps); have f := facts h h'
  refine ⟨L, (lemma31 h h' g.flag).2 fun c p t => ⟨(graph_ranks h h' g p t).1.ge, max_le (graph_ranks h h' g p t).2.le ?_⟩⟩
  rcases le_total t 0 with z | z
  · exact (isExcess.of_le (le_iSup_of_le 0 (by simp [h.flag_m.top, h'.flag_m.top z]))).trans_le bot_le
  rw [← inf_top_eq (L c), ← f.union, Space.Sub.inf_iSup f.mono.directed_le, isExcess.iSup (Monotone.directed_le fun _ _ l => inf_le_inf_left _ (f.mono l))]
  refine iSup_le fun T₀ => ?_
  obtain ⟨T, q, l, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop T₀).and ((eventually_ge_atTop c).and (eventually_ge_atTop t)))).exists
  have m {a} (u : 0 ≤ a) (v : a ≤ T) : ∃ s ∈ Icc 0 1, T * s = a := ⟨_, unitInterval.div_mem u q.le v, mul_div_cancel₀ _ q.ne'⟩
  obtain ⟨c, u, rfl⟩ := m p x; obtain ⟨t, v, rfl⟩ := m z y
  have lim : Tendsto (fun k : ℕ => area A A' (T ^ 2 * (tri (t - c) + 31 * (k : ℝ)⁻¹))) atTop (𝓝 (area A A' (T ^ 2 * (tri (t - c) + 31 * 0)))) :=
    ENNReal.tendsto_ofReal ((((tendsto_inv_atTop_nhds_zero_nat.const_mul _).const_add _).const_mul _).const_mul _)
  obtain ⟨_, _, w, -⟩ := steps T q 1 one_pos; rw [mul_zero, add_zero, ← w.u.tri_mul] at lim
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun k r => ?_)
  obtain ⟨_, _, w, s⟩ := steps T q k r; obtain ⟨G, s⟩ := s c u
  grw [f.mono (l.trans (mul_one T).ge), w.excess_R le_rfl inf_le_right]; refine area_mono h h' ?_; gcongr
  grw [w.ind_inf, (w.ind_R (by simp)).1, excess_triangle₄ _ (w.P.bands k k c), excess_le_dist₂ _ (w.P.bands k k c), (w.isHalf g u).dist_all,
    excess_triangle₄ _ (w.P.M t), (s.fits_bands v).m, (w.ind_M v).2, Leg.sq_le]
  linarith

omit h h'

theorem lemma32 [Lines.Theory] [a : A.IsLine] [a' : A'.IsLine] : A.HasGraph A' ↔ Test A A' :=
  ⟨fun ⟨_, g⟩ => test_of_steps a.1 a'.1 fun _ p _ q => let ⟨_, w⟩ := (eventually_view a.1 a'.1 p q).exists
    ⟨_, _, w, fun _ m => ⟨_, w.isStep ((Lines.Theory.out Ω).straight g) m⟩⟩, hasGraph_of_test a.1 a'.1⟩

theorem truncations [Lines.Theory] : Truncations :=
  ⟨eventually_full, truncate_map, fun {Ω _ _ _ _ a a'} ⟨_, g⟩ _ => close_of_graph a.1 a'.1 ((Lines.Theory.out Ω).straight g), graph_of_close⟩

end GaussianFoundations.Moduli.Tripod
