import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.BogomolovInequality
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Roofs RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Filter Topology Truth

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {α β : F.S.SystemClass₂}

theorem Lowering.sq_cls_le (low : Lowering e α) (nef : Nef α) {X} (x : F.S.Fixed X) (le : F.S.cls X ≼ (1, 0)) :
    dot (F.S.cls X) (F.S.cls X) ≤ dot α (F.S.cls X) := by
  set b := dot (F.S.cls X) (F.S.cls X) / 2 with hb
  have b1 : b ≤ 1 := by have := le.dot (nef_cls X); have a := le.fst 0; have b := le.fst 1; simp at this a b; linarith
  have a0 := nef.fst_nonneg 0
  have a1 := nef.fst_nonneg 1
  have h0 := nef.dot_nonneg (nef_cls X)
  let h (ε : ℝ) := dot α (F.S.cls X) + 4 * ε * (α.1 0 + α.1 1)
  suffices 1 ≤ 1 - b + dot α (F.S.cls X) / 2 by linarith
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => (1 + 4 * ε) * (1 - (b - ε) + 4 * ε) + 6 * ε + (1 + 4 * ε) * (1 + ε) * h ε / 2)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [h]))) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε ⟨e0, e1⟩
  let g := e.change.toChange.family
  obtain ⟨B, box⟩ := K.S.V.family.exists_box (a := fun _ => 1) fun _ => zero_le_one
  have y := (g.box box).even.rational
  have prec : F.S.V.family.Precedes (fun _ => X) (g.sys B) := precedes_of_le (ε := -1) x .one (le.congr (by ext <;> simp; ring)) x y (by
    rw [cls_box (g.box box), ← Pi.one_def, Varieties.cls_one]; module)
  obtain ⟨u, ⟨R, a, r, i, j, -, few⟩, pos, many, full⟩ := ((eventually_cuts_of_precedes prec x.over y e0).and
    (iteratedSlowFilter_of_slow (slow_pos.and ((Varieties.hull_slow x).and (Varieties.hull_slow (𝓕 := K.S.V.family) box.even.rational))))).exists
  rw [vol_box (g.box box), one_pow] at few
  rw [Varieties.volume_eq_vol (.cls _)] at many full
  rw [vol_box box] at full
  rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, ← hb] at many
  have l : 0 ≤ 2 / ε := by positivity
  obtain ⟨T, pad, few, thin⟩ := (((g.scale u).eventually_isPad₂ _).and (((Jets.tendsto_hullIn_map (g.scale u) r.over l).eventually_lt_const (few _ l)).and
    (Varieties.eventually_width_le_of_mem _ e0))).exists
  have t := pad.box.even
  have o : (F.S.V.family.scale u).Over fun n => X ^ u n := x.over.pows u
  have o' : (K.S.V.family.scale u).Over fun n => B n ^ u n := box.even.over.pows u
  obtain ⟨P, c, into, back⟩ := Nagata.exists_converges t.rational
  have many : b - ε < (F.S.V.family.scale u).hullIn (P * fun n => X ^ u n) T.κ 1 := by
    grw [← ((into.mul_right o).covers (t.over.mul o) (c.rational.over.mul o)).hullIn_le (c.rational.over.mul o) (t.over.mul o) T.κ_pos zero_le_one,
      ← pad.hull_le o zero_le_one, many 1 zero_le_one, min_eq_left b1]
    linarith
  have deg i := (c.tendsto i).eventually_le_const (u := 2 * ε) (by
    grw [back.deg_le c.rational.over t.rational, t.deg_eq, thin i (by simp)]; linarith)
  refine le_trans (by simp [full]) ((hull_le_of_small_height T.isPad o' zero_le_one (h := (1 + 4 * ε) * (1 + ε) * h ε) (c := (1 + 4 * ε) * (1 - (b - ε) + 4 * ε))
    (η := 6 * ε) (by positivity) ?_).trans_eq (by ring))
  filter_upwards [back.mul i ε e0, j.mul_left t.over ε e0, c.term, deg 0, deg 1, t.over.mul r.over, (g.scale u).over (T.over.mul o'),
    (g.scale u).sys_mul T.over o', g.sys_pows box.even.over u, (Varieties.tendsto_hullIn (t.over.mul r.over) T.κ_pos l).eventually_lt_const few,
    (Varieties.tendsto_hullIn (c.rational.over.mul o) T.κ_pos zero_le_one).eventually_const_lt many] with n i j (p : F.S.Fixed (P n)) d0 d1 r o mul pow few many
  have z := T.κ_pos n
  refine HasSmallHeightSubsystem.lower ?_ low
  rw [← e.change.toChange_sys, mul_assoc _ (h ε)]
  rw [← show _ = ((g.scale u).sys T.sys * bundle u (g.sys B)) n from mul.trans (congrArg₂ (· * ·) rfl pow)] at j
  refine small_height_of_incl (X := P n * X ^ u n) i j (p.mul (x.pow _)) o r nef e0 e1 z (by linarith) ((div_lt_iff₀ z).1 few)
    (by simpa using! ((lt_div_iff₀ z).1 many).le) ?_
  rw [div_le_iff₀ (Varieties.unit_pos ..), Varieties.unit_scale _ pos] at d0 d1
  grw [cls_mul p (x.pow _), cls_pow x, dot_add_right, nef.dot_le (nef_cls (P n)), (p.cls_fst 0).trans_le d0, (p.cls_fst 1).trans_le d1, Varieties.unit_scale _ pos]
  simp [h]; linarith

theorem Lowering.sq_le (low : Lowering e α) (nef : Nef α) (n : Nef β) (le : β ≼ (1, 0)) : dot β β ≤ dot α β := by
  obtain ⟨X, -, t⟩ := n.exists_tendsto
  have s : Tendsto (fun j => (1 + 4 * dist (F.S.cls (X j)) β)⁻¹ • F.S.cls (X j)) atTop (𝓝 β) := by
    simpa using ((((tendsto_iff_dist_tendsto_zero.1 t).const_mul 4).const_add 1).inv₀ (by simp)).smul t
  refine le_of_tendsto_of_tendsto' (s.dot s) (tendsto_const_nhds.dot s) fun j => ?_
  have p : 0 < 1 + 4 * dist (F.S.cls (X j)) β := by positivity
  obtain ⟨Y, y, eq⟩ := exists_cls_smul (S := F.S) (X j) (inv_pos.2 p).le
  refine eq ▸ low.sq_cls_le nef y (le_of_dot_le fun γ n => ?_)
  grw [eq, dot_smul_right, inv_mul_le_iff₀ p, dot_le_of_near (β := β) n le_rfl, le.dot n]
  simp; linarith

end SteinbergRankThree.Descent
