import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FreeLatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P ι : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Z a b : Deg H} {t x : ℝ}

structure Polarises (k : ℕ) (X : Summit.Model P d) (Z : Deg H) extends Diagonal.Fibration X where
  dim : k + toFibration.e = d
  cvx : Cvx Z
  under : ∃ n : ℕ, X.Effective ((n : ℝ) • toFibration.Z - Z.1)
  above : ∃ n > (0 : ℝ), toFibration.Z ≤ n • Z.1

namespace Polarises
variable (B : Polarises e X Z)

theorem exists_limit (c : Cvx a) : ∃ v, Tendsto (fun N : ℝ => X.vol ↑(a + N • Z) / N ^ B.e) atTop (𝓝 v) := by
  have cv {N : ℝ} (z : 0 ≤ N) := c.add (B.cvx.smul z)
  obtain ⟨v, lim⟩ : ∃ v, Tendsto (fun N : ℕ => X.vol ↑(a + (N : ℝ) • Z) / N ^ B.e) atTop (𝓝 v) := by
    obtain ⟨⟨p, eq⟩, n, l⟩ := And.intro (PolyFun.exists_line (Free.sheaf X.self one_pos H).hilbert a Z) B.under
    replace eq (N : ℕ) : X.vol ↑(a + (N : ℝ) • Z) / N ^ B.e = p.eval (N : ℝ) / (.X ^ B.e : Polynomial ℝ).eval (N : ℝ) := by
      rw [← eq, ← Nat.cast_smul_eq_nsmul ℝ, ((Free.sheaf X.self one_pos H).hilbert_eq (cv N.cast_nonneg)).trans (Free.dim_module (Y := X.self) (pos := one_pos) (cv N.cast_nonneg))]; simp
    have top := tendsto_natCast_atTop_atTop (R := ℝ)
    simp only [eq]
    obtain k | k | k := lt_trichotomy p.degree (.X ^ B.e : Polynomial ℝ).degree
    · exact ⟨_, (p.div_tendsto_atTop_zero_of_degree_lt _ k).comp top⟩
    · exact ⟨_, (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ k).comp top⟩
    obtain ⟨N, big, z⟩ := ((top.eventually ((p.abs_div_tendsto_atTop_atTop_of_degree_gt _ k (by simp)).eventually_gt_atTop (X.vol (a.1 + (n : ℝ) • B.Z)))).and (eventually_gt_atTop 0)).exists
    rw [← eq, abs_of_nonneg (div_nonneg (Free.vol_nonneg X (cv N.cast_nonneg)) (by positivity)), lt_div_iff₀' (by positivity)] at big
    have le (N : ℕ) : X.Effective (N • ((n : ℝ) • B.Z - Z.1)) := N.rec (.of_nonneg (zero_nsmul _).ge) fun _ h => (h.add l).mono (succ_nsmul ..).ge
    exact (big.not_ge (le_trans (Effective.vol_le ((le N).mono (le_of_eq (by push_cast; module))) (cv N.cast_nonneg) (Divisors.add_mem c (B.isConvex_Z _))) (B.vol_tiles c n z))).elim
  have key {f : ℝ → ℕ} (top : Tendsto f atTop atTop) (near : Tendsto (fun x => f x / x) atTop (𝓝 1)) : Tendsto (fun N : ℝ => X.vol ↑(a + (f N : ℝ) • Z) / N ^ B.e) atTop (𝓝 v) := by
    refine .congr' ((top.eventually_gt_atTop 0).mono fun N z => ?_) (by simpa only [one_pow, mul_one] using (lim.comp top).mul (near.pow B.e))
    simp only [Function.comp, div_pow]; field_simp
  refine ⟨v, tendsto_of_tendsto_of_tendsto_of_le_of_le' (key tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop) (key tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop) ?_ ?_⟩ <;>
    refine (eventually_ge_atTop 0).mono fun N z => div_le_div_of_nonneg_right (vol_le X (cv (by positivity)) ?_) (by positivity)
  exacts [(B.cvx.smul (sub_nonneg.2 (Nat.floor_le z))).congr, (B.cvx.smul (sub_nonneg.2 (Nat.le_ceil N))).congr]

def vol (a : Deg H) : ℝ := limUnder atTop fun N : ℝ => X.vol ↑(a + N • Z) / N ^ B.e

theorem tendsto (c : Cvx a) (z : 0 < x) (n : ℝ) : Tendsto (fun N : ℝ => X.vol ↑(a + (x * N + n) • Z) / N ^ B.e) atTop (𝓝 (x ^ B.e * B.vol a)) := by
  have top := tendsto_atTop_add_const_right _ n (tendsto_id.const_mul_atTop z)
  refine .congr' (((top.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).mono fun N ⟨(p : 0 < x * N + n), q⟩ => ?_)
    (((((tendsto_const_nhds (x := n)).div_atTop tendsto_id).const_add x).trans_eq (congrArg 𝓝 (add_zero x)) |> Tendsto.pow <| B.e).mul ((tendsto_nhds_limUnder (B.exists_limit c)).comp top))
  simp only [Function.comp, id, add_zero, add_div' _ _ _ q.ne', div_pow]; field_simp

theorem vol_smul (c : Cvx a) (z : 0 < t) : B.vol (t • a) = t ^ e * B.vol a := mul_left_cancel₀ (pow_pos z B.e).ne' <|
  (tendsto_nhds_unique_of_eventuallyEq (B.tendsto (c.smul z.le) z 0) ((B.tendsto c one_pos 0).const_mul (t ^ d)) ((eventually_ge_atTop 0).mono fun N l => by
    dsimp only; rw [← mul_div_assoc, ← X.vol_smul (c.add (B.cvx.smul (by positivity))) z.le]; congr 2; push_cast; module)).trans (by simp only [← B.dim]; ring)

variable (X Z) in
def GenericFibreLe (a b : Deg H) : Prop := ∀ t > (0 : ℝ), ∃ n ≥ (0 : ℝ), X.Effective ↑(t • b + n • Z - t • a)

theorem le_of_le (l : a.1 ≤ b.1) : GenericFibreLe X Z a b := fun _ z => ⟨0, le_rfl, .of_nonneg (by simpa using smul_le_smul_of_nonneg_left l z.le)⟩

theorem GenericFibreLe.add {a' b'} (h : GenericFibreLe X Z a b) (k : GenericFibreLe X Z a' b') : GenericFibreLe X Z (a + a') (b + b') := fun t z =>
  let ⟨_, x, h⟩ := h t z; let ⟨_, y, k⟩ := k t z; ⟨_, add_nonneg x y, (h.add k).mono (le_of_eq (by push_cast; module))⟩

theorem GenericFibreLe.smul (h : GenericFibreLe X Z a b) (p : 0 < x) : GenericFibreLe X Z (x • a) (x • b) := fun t z => by simpa only [mul_smul] using h _ (mul_pos z p)

theorem vol_mono (h : GenericFibreLe X Z a b) (ca : Cvx a) (cb : Cvx b) : B.vol a ≤ B.vol b := by
  obtain ⟨n, z, h⟩ := h 1 one_pos
  simpa using le_of_tendsto_of_tendsto (B.tendsto ca one_pos 0) (B.tendsto cb one_pos n) ((eventually_ge_atTop 0).mono fun N l => div_le_div_of_nonneg_right
    (Effective.vol_le (h.mono (le_of_eq (by push_cast; module))) (ca.add (B.cvx.smul (by positivity))) (cb.add (B.cvx.smul (by positivity)))) (by positivity))

theorem vol_pos (c : Cvx a) (l : X.first ≤ a.1) : 0 < B.vol a := by
  obtain ⟨⟨v, z, big⟩, n, p, le⟩ := And.intro B.big B.above
  refine pos_of_mul_pos_right (z.trans_le (ge_of_tendsto ((B.tendsto c p 0).comp tendsto_natCast_atTop_atTop) ((eventually_gt_atTop 0).mono fun N k =>
    (le_div_iff₀ (by positivity)).2 ((big N).trans ?_)))) (by positivity)
  exact Free.vol_mono X (Divisors.add_mem X.isConvex_first (B.isConvex_Z N)) (c.add (B.cvx.smul (by positivity)))
    (add_le_add l (by push_cast; rw [add_zero, mul_comm, mul_smul]; exact smul_le_smul_of_nonneg_left le N.cast_nonneg))

include B in
set_option maxHeartbeats 800000 in
theorem hasVolumes [NeZero e] {W : Widths X} {Q : ℕ → P → ℝ} (deg : ∀ j, Q j ∈ Deg H ∧ W.W j ∈ Deg H) (cv : ∀ j, IsConvex (Q j)) (mono : Monotone Q) (pos : 0 ≤ Q)
    (close : ∃ a, Cvx a ∧ ∀ m, GenericFibreLe X Z ⟨_, (deg m).1⟩ a) (narrow : ∃ C > (0 : ℝ), ∀ m, ∃ j, GenericFibreLe X Z ⟨_, (deg m).2⟩ (C • ⟨_, (deg j).1⟩)) {c : LevelIndexing ι} {𝒰 : Ultrafilter (ι × ℕ)}
    (runs : c.Runs (𝒰.map Prod.fst)) (nested : ∀ p : ι × ℕ → Prop, (∀ᶠ i in 𝒰.map Prod.fst, ∀ᶠ n in late, p (i, n)) → ∀ᶠ q in 𝒰, p q) {N : ι × ℕ → ℝ}
    (top : ∀ i, Tendsto (N ⟨i, ·⟩) late atTop) {w : ι → Deg H} (cw : ∀ i, Cvx (w i) ∧ 0 ≤ (w i).1) (small : ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒰.map Prod.fst, (w i).1 ≤ ε • W.W (c.idx i))
    {b y : ℝ} (b0 : 0 < b) (y0 : 0 < y) :
    HasVolumes e W Q c.fst 𝒰 (fun q => ↑(b • N q • Z + y • w q.1)) (fun q => X.vol (Q (c.idx q.1) + ↑(N q • Z) + ↑(w q.1))) (b ^ B.e) := by
  let Q' j : Deg H := ⟨_, (deg j).1⟩; let W' j : Deg H := ⟨_, (deg j).2⟩
  have cQ (j) : Cvx (Q' j) := cv j
  have cW (j) : Cvx (W' j) := W.convex j
  obtain ⟨⟨a, ca, close⟩, C, C0, narrow⟩ := And.intro close narrow
  have bdd : BddAbove (.range (B.vol <| Q' ·)) := ⟨_, Set.forall_mem_range.2 fun m => B.vol_mono (close m) (cQ m) ca⟩
  set L := ⨆ j, B.vol (Q' j)
  have L0 : 0 < L := let ⟨j, l⟩ := narrow 0
    (pos_of_mul_pos_right ((B.vol_pos (cW 0) (W.le 0)).trans_le ((B.vol_mono l (cW 0) ((cQ j).smul C0.le)).trans (B.vol_smul (cQ j) C0).le)) (by positivity)).trans_le (le_ciSup bdd j)
  let V (b y : ℝ) (D : P → ℝ) (q : ι × ℕ) := X.vol (D + ↑(b • N q • Z + y • w q.1)) / N q ^ B.e
  have inner {b y} (b0 : 0 < b) (y0 : 0 < y) {D : Deg H} (x : Cvx D) (i) : Tendsto (V b y D ⟨i, ·⟩) late (𝓝 (b ^ B.e * B.vol (D + y • w i))) :=
    ((B.tendsto (x.add ((cw i).1.smul y0.le)) b0 0).comp (top i)).congr fun n => congrArg (X.vol · / _) (by push_cast; module)
  have up {b y t r : ℝ} (b0 : 0 < b) (y0 : 0 < y) (t0 : 0 ≤ t) (lt : b ^ B.e * (t ^ e * L) < r) : ∀ᶠ ε : ℝ in 𝓝 0, 0 ≤ ε → ∀ᶠ q in 𝒰, V b y (t • Q (c.idx q.1) + ε • W.W (c.idx q.1)) q < r := by
    obtain ⟨δ, z, lt⟩ := ((Continuous.tendsto' (f := fun δ : ℝ => b ^ B.e * ((t + δ * C) ^ e * L)) (by fun_prop) 0 _ (by simp)).eventually_lt_const lt).exists_gt
    filter_upwards [eventually_lt_nhds z] with ε l ε0
    refine nested _ ((small _ (div_pos (sub_pos.2 l) y0)).mono fun i small => ?_)
    have x := ((cQ (c.idx i)).smul t0).add ((cW (c.idx i)).smul ε0)
    obtain ⟨j, narrow⟩ := narrow (c.idx i)
    refine (inner b0 y0 x i).eventually_lt_const (lt.trans_le' (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    calc _ ≤ B.vol (t • Q' (c.idx i) + δ • W' (c.idx i)) := B.vol_mono (le_of_le (by push_cast; grw [small]; exact le_of_eq (by simp only [W']; match_scalars <;> field_simp; ring)))
            (x.add ((cw i).1.smul y0.le)) (((cQ _).smul t0).add ((cW _).smul z.le))
      _ ≤ B.vol (t • Q' (c.idx i) + δ • C • Q' j) := B.vol_mono ((le_of_le le_rfl).add (narrow.smul z)) (((cQ _).smul t0).add ((cW _).smul z.le)) (((cQ _).smul t0).add (((cQ j).smul C0.le).smul z.le))
      _ ≤ B.vol ((t + δ * C) • Q' (max (c.idx i) j)) := B.vol_mono (le_of_le (by push_cast; rw [add_smul, mul_smul]; gcongr <;> exact mono (by simp)))
            (((cQ _).smul t0).add (((cQ j).smul C0.le).smul z.le)) ((cQ _).smul (by positivity))
      _ ≤ _ := (B.vol_smul (cQ _) (by positivity)).trans_le (mul_le_mul_of_nonneg_left (le_ciSup bdd _) (by positivity))
  have low {b y t r : ℝ} (b0 : 0 < b) (y0 : 0 < y) (t0 : 0 < t) (lt : r < b ^ B.e * (t ^ e * L)) :
      ∃ j, ∀ D : ι → Deg H, (∀ᶠ i in 𝒰.map Prod.fst, Cvx (D i) ∧ t • Q j ≤ (D i).1) → ∀ᶠ q in 𝒰, r < V b y (D q.1) q := by
    rw [← mul_assoc, ← div_lt_iff₀' (by positivity)] at lt
    refine (exists_lt_of_lt_ciSup lt).imp fun j lt D h => nested _ (h.mono fun i h => (inner b0 y0 h.1 i).eventually_const_lt ?_)
    rw [div_lt_iff₀' (by positivity), mul_assoc, ← B.vol_smul (cQ j) t0] at lt
    exact lt.trans_le (mul_le_mul_of_nonneg_left (B.vol_mono (le_of_le (le_add_of_le_of_nonneg h.2 (smul_nonneg y0.le (cw i).2))) ((cQ j).smul t0.le) (h.1.add ((cw i).1.smul y0.le))) (by positivity))
  have rows {b y t : ℝ} (b0 : 0 < b) (y0 : 0 < y) (t0 : 0 < t) : Tendsto (fun q => V b y (t • Q (c.idx q.1)) q) 𝒰 (𝓝 (b ^ B.e * (t ^ e * L))) := tendsto_order.2
    ⟨fun r lt => let ⟨j, h⟩ := low b0 y0 t0 lt; h (fun i => t • Q' (c.idx i)) ((runs.later fun _ => j).mono fun i l => ⟨(cQ _).smul t0.le, smul_le_smul_of_nonneg_left (mono l) t0.le⟩),
      fun r lt => by simpa only [zero_smul, add_zero] using (up b0 y0 t0.le lt).self_of_nhds le_rfl⟩
  have unit := rows one_pos one_pos one_pos
  simp only [one_pow, one_mul] at unit
  have N0 : ∀ᶠ q in 𝒰, 0 < N q := nested _ (.of_forall fun i => (top i).eventually_gt_atTop 0)
  have ratio := N0.mono fun q z (D) => show V b y D q / V 1 1 ((1 : ℝ) • Q (c.idx q.1)) q = X.vol (D + ↑(b • N q • Z + y • w q.1)) / X.vol (Q (c.idx q.1) + ↑(N q • Z) + ↑(w q.1)) by
    simp only [V, one_smul, Submodule.coe_add, add_assoc, div_div_div_cancel_right₀ (pow_pos z _).ne']
  have lim {t : ℝ} (z : 0 < t) := ultralimit_eq_iff_tendsto.2 (ENNReal.tendsto_ofReal (((rows b0 y0 z).div unit L0.ne').congr' (ratio.mono fun _ h => h _)))
  simp only [← mul_assoc, mul_div_cancel_right₀ _ L0.ne', ENNReal.ofReal_mul (pow_pos b0 _).le] at lim
  refine ⟨pow_pos b0 _, ⟨fun z => (lim (Rat.cast_pos.2 z)).ge, fun {t} z => tendsto_order.2 ⟨fun r lt => ?_, fun r lt => ?_⟩⟩, fun {t r} z lt => ?_⟩
  · have z : (0 : ℝ) < t := Rat.cast_pos.2 (z.lt_of_ne' fun k => by simp [k, NeZero.ne e] at lt)
    refine eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => lt.trans_le ((lim z).ge.trans (ultralimit_mono (N0.mono fun q l => ENNReal.ofReal_le_ofReal ?_)))
    have x := ((B.cvx.smul l.le).smul b0.le).add ((cw q.1).1.smul y0.le)
    exact div_le_div_of_nonneg_right (vol_le X (b := (t : ℝ) • Q' (c.idx q.1) + ε • W' (c.idx q.1) + (b • N q • Z + y • w q.1)) (((cQ (c.idx q.1)).smul z.le).add x) ((cW (c.idx q.1)).smul p.le).congr)
      (Free.vol_nonneg X (((cQ _).add (B.cvx.smul l.le)).add (cw _).1))
  · rw [← ENNReal.ofReal_mul (pow_pos b0 _).le] at lt
    obtain ⟨s, -, lt, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
    obtain ⟨x, lt, l⟩ := exists_between (mul_lt_mul_of_pos_right (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1 L0)
    filter_upwards [nhdsWithin_le_nhds (up b0 y0 (Rat.cast_nonneg.2 z) ((mul_assoc ..).symm.trans_lt lt)), self_mem_nhdsWithin] with ε h p
    refine k.trans_le' (ultralimit_le ?_)
    filter_upwards [h (le_of_lt p), ratio, unit.eventually_const_lt L0, (unit.const_mul s).eventually_const_le l] with q h eq z l
    exact ENNReal.ofReal_le_ofReal ((eq _).ge.trans ((div_le_iff₀ z).2 (h.le.trans l)))
  obtain ⟨x, l, lt⟩ := exists_between (mul_lt_mul_of_pos_right lt L0)
  refine (low b0 y0 (Rat.cast_pos.2 z) (lt.trans_eq (mul_assoc ..))).imp fun j h => ?_
  filter_upwards [h (fun _ => (t : ℝ) • Q' j) (.of_forall fun _ => ⟨(cQ j).smul (by positivity), le_rfl⟩), ratio, unit.eventually_const_lt L0, (unit.const_mul r).eventually_lt_const l] with q h eq z l
  exact ((lt_div_iff₀ z).2 (l.trans h)).trans_eq (eq _)

end Polarises

end FormsAsCovers.Summit.Robustness.Covers
