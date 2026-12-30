import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.LocallyDivisibleEquation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.ApproximateEquality

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset FormsAsCovers.Language Transport
open FormsAsCovers.Tests.Mods (row res ext_res)
open FormsAsCovers.Shear (tw twAdd)
open Language.Thick (coh)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {g h h' q q' : G} {C K : ℝ} {y : Form 𝒜} {E I N : 𝔸.Mod R}

theorem IsSplit.mono (s : IsSplit A h q C y E I N) (l : C ≤ K) : IsSplit A h q K y E I N := { s with image_le := s.image_le.mono l, kernel_le := s.kernel_le.mono l }

theorem IsSplit.change (s : IsSplit A h q C y E I N) (n : h ∈ A.nef) (n' : h' ∈ A.nef) (one : 1 ≤ K) (d : Dom A (K • h) h') (e : Dom A (K • h') h) (l : Dom A q q') :
    IsSplit A h' q' (changeCostConstant r K * C) y E I N :=
  have like {Y : 𝔸.Mod R} : Like A h q Y E → Like A h' q' Y E := fun ⟨⟨_, u⟩, k, v⟩ => ⟨⟨_, u.change n n' one d e⟩, fun _ d => k (l.trans d), v⟩
  ⟨like s.1, like s.2, s.3.change n n' one d e, s.4.change n n' one d e, s.kills, fun _ a => s.test fun _ _ _ e x y z => a e (like x) (like y) (like z)⟩

theorem loss_add_le (dy : Dom A h y.g) (dq : Dom A h q) (dg : Dom A h g) (s) (E : 𝔸.Mod R) :
    loss (q + y.g) g s E ≤ loss q g s E + (1 + cost r 1) * (hypersurfaceConstantCost r * loss h y.g y.x E) := by
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r r; have := loss_nonneg h y.g y.x E
  rw [← sub_le_iff_le_add', loss_eq_sum, loss_eq_sum, ← sum_sub_distrib, hypersurfaceConstantCost_def]
  refine (sum_le_card_nsmul _ _ (cost r r * ((1 + cost r 1) * ((1 + cost r 1) ^ r * loss h y.g y.x E))) fun n m => ?_).trans_eq (by simp; ring)
  rw [mem_range_succ_iff] at m
  have l := IsSize.le_total (isSize_lossAt 0 g s) h ((tw 𝔸 R (n • q)).obj (res (y ^ n) E))
  have b := (isSize_lossAt (n • q) (n • q + g) s).le_add (ext_res (y ^ n) E)
  grw [← loss_eq, lossAt_tw, zero_add, add_comm g, loss_tw dy.nef (K := r) ((dq.smul n.cast_nonneg).of_le (y := r) dy.nef (mod_cast m)).congr,
    loss_le_size dy.nef (K := 1) dg.congr, size_res_pow dy, pow_le_pow_right₀ (by linarith) m] at l
  erw [lossAt_tw, pow_g, add_right_comm, ← smul_add] at b
  linarith

end

open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem of_mul)
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c h g w : Deg H} {t : Y.Ring} {K θ : ℝ}
  {R : Type} [Ring R] [BigLength R]

theorem loss_le_of_broad (nef : IsConvex h.1) (pos : 0 ≤ w.1) (dom : Dom (Y.all.rich H) (K • h) (w - g)) (m : t ∈ Y.all.sec g) (k : Y.IsBroad ↑(g - w) t) (E : (Y.all.axes H).Mod R) :
    loss h w (Y.all.of w 1) E ≤ (1 + cost d K) * loss h g (Y.all.of g t) E := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (g - w)).exists
  choose x mem e using fun i => Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem i))
  have b (i) : x i * t ∈ Y.all.sec ↑(n • (Y.all.axes H).h + (g - w)) := k.mem c le_rfl (mem i)
  have comm (i j) : x i * x j = x j * x i := by
    simpa only [← e, map_mul, Tests.Filtration.value_of (mem _)] using congrArg Y.all.value (((Y.all.axes H).central i ((Y.all.axes H).x j ^ n)).pow_left n).eq
  grw [add_mul, one_mul, ← loss_tw nef dom, loss_eq_sum, loss_eq_sum, loss_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [lossAt_tw, add_add_sub_cancel]
  refine lossAt_le_of_charts (n := n) (β := fun i => Y.all.of (n • (Y.all.axes H).h + (g - w)) (x i * t)) (fun i j => ?_) (by simpa using of_mem (F := Y.all) w 1)
    (fun s => by exact (Subring.mem_center_iff.1 (Y.all.cen w 1).2 s).symm) (fun i => ?_) ..
  · rw [← e, ← e, ← of_mul (mem i) (b j) rfl, ← of_mul (mem j) (b i) rfl, ← mul_assoc, comm, mul_assoc]
  · rw [← e, ← of_mul (mem i) m rfl, ← of_mul (b i) (Y.all.one pos) (g'' := n • (Y.all.axes H).h + g) (by abel), mul_one]

theorem rank_le_of_broad (pos : 0 ≤ w.1) (m : t ∈ Y.all.sec g) (k : Y.IsBroad ↑(g - w) t) (eq : b - c = w) (a j) (E : (Y.all.axes H).Mod R) :
    rank ((coh j E).act a b (Y.all.of g t)) ≤ len ((coh j E).obj c) := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (g - w)).exists
  choose x mem e using fun i => Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem i))
  have b (i) : x i * t ∈ Y.all.sec ↑(n • (Y.all.axes H).h + (g - w)) := k.mem c le_rfl (mem i)
  have comm (i j) : x i * x j = x j * x i := by
    simpa only [← e, map_mul, Tests.Filtration.value_of (mem _)] using congrArg Y.all.value (((Y.all.axes H).central i ((Y.all.axes H).x j ^ n)).pow_left n).eq
  refine rank_le_of_charts (n := n) (β := fun i => Y.all.of (n • (Y.all.axes H).h + (g - w)) (x i * t)) (y := Y.all.of w 1) (fun i j => ?_) (by rw [eq]; exact of_mem ..)
    (fun s => by exact (Subring.mem_center_iff.1 (Y.all.cen w 1).2 s).symm) (fun i => ?_) ..
  · rw [← e, ← e, ← of_mul (mem i) (b j) rfl, ← of_mul (mem j) (b i) rfl, ← mul_assoc, comm, mul_assoc]
  · rw [← e, ← of_mul (mem i) m rfl, ← of_mul (b i) (Y.all.one pos) (g'' := n • (Y.all.axes H).h + g) (by abel), mul_one]

theorem tsum_hrank_le (pos : 0 ≤ w.1) (eff : 0 ≤ b.1) (m : t ∈ Y.all.sec g) (k : Y.IsBroad ↑(g + b - w) t) (eq : a + b + g - c = w) (E : (Y.all.axes H).Mod R) :
    ∑' j, hrank (E.obj.times ((Y.all.cox H).form b).cen b) a j ≤ .ofReal (row E c + lossAt (a + b) (a + b + g) (Y.all.of g t) E) := by
  have sum := (hasSum_row E c).add (hasSum_lossAt (a + b) (a + b + g) (Y.all.of g t) E)
  have le (j) : rank ((coh j E).act a (a + b) ((Y.all.cox H).form b).x) ≤ len ((coh j E).obj c) + isoError ((coh j E).act (a + b) (a + b + g) (Y.all.of g t)) := by
    refine (RamanujanBound.Average.Link.rank_le_comp_add _ _).trans (add_le_add_left ?_ _)
    rw [show ((Y.all.cox H).form b).x = Y.all.of b 1 from ite_eq_left eff, GrMod.act_comp _ (by simpa using of_mem (F := Y.all) b 1),
      ← of_mul m (Y.all.one eff) rfl, mul_one]
    exact rank_le_of_broad pos (mul_one t ▸ Y.all.mul m (Y.all.one eff)) k eq ..
  rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => (rank_nonneg _).trans (le j)) sum.summable]
  exact ENNReal.tsum_le_tsum fun j => (hrank_eq ((Y.all.cox H).form b) ..).trans_le (ENNReal.ofReal_le_ofReal (le j))

variable (X) in
theorem exists_near_split [NeZero d] (one : 1 ≤ K) : ∃ C > 0, ∀ {Y : X.Over} {H} {q Ω W g : Deg H}, IsAmple (Y.all.rich H) q → Ω ∈ (Y.all.rich H).nef → 0 ≤ Ω.1 → 0 ≤ W.1 →
    Dom (Y.all.rich H) (K • q) W → IsConvex g.1 → Dom (Y.all.rich H) q g → X.Effective (g.1 - (Ω.1 - W.1)⁺) → 
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), ∃ I N,
      IsSplit (Y.all.rich H) (q + Ω) q C ((Y.all.cox H).form W) E I N ∧ size (q + Ω) I ≤ C * (size q E + thin (injective Y H) (q + Ω) g E) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (factors d + 1) * (reach d + 1) * K := ⟨_, rfl⟩
  have big : 1 ≤ M := hM ▸ one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) one
  obtain ⟨κ, p, e⟩ : ∃ κ > (0 : ℝ), M * κ = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have l : κ ≤ 1 := by nlinarith only [big, p, e]
  have c₁ := cost_twist_constant_pos d M; have c₂ := cost_twist_constant_pos d (reach d + 2); have c₃ := (scale d).one_le_C
  obtain ⟨C, z, l₁, l₂⟩ := ((Filter.eventually_gt_atTop 0).and ((Filter.eventually_ge_atTop (changeCostConstant d M * ((1 + imageCostMassFactor d) * sliceCostConst d))).and
    (Filter.eventually_ge_atTop (cost d M * ((scale d).C * (6 * (ghostCostConstant d * (factors d * ((reach d + 1) * cost d (reach d + 2)))))))))).exists
  refine ⟨C, z, fun {Y H q Ω W g} am nef pos W0 dom cg dg eff R _ _ _ E => ?_⟩
  obtain ⟨t, unit, broad⟩ := eff Y
  have m : t ∈ Y.all.sec g := one_mul t ▸ broad.mem cg (by simp [posPart_nonneg]) (Y.all.one le_rfl)
  have n := am.nef; have n' := (am.add nef).nef
  have am' := am.add ((Y.all.rich H).nef.smul_mem p.le nef)
  have rest : 0 ≤ (reach d + 1) * κ := by positivity
  have y0 : 0 ≤ (Y.all.cox H).ord (((reach d + 1) * κ) • W) := smul_nonneg rest W0
  have small {k : ℕ} (le : k ≤ factors d + 1) : k * ((reach d + 1) * κ) * K ≤ 1 := by
    have : (k : ℝ) ≤ factors d + 1 := mod_cast le
    grw [this]; exact le_of_eq (.trans (by rw [hM]; ring) e)
  have dy {k : ℕ} (le : k ≤ factors d + 1) : Dom (Y.all.rich H) q (k • ((reach d + 1) * κ) • W) :=
    (Dom.of_le n (g := k • ((reach d + 1) * κ) • W) (dom.smul (x := k * ((reach d + 1) * κ)) (by positivity)).congr (small le)).congr
  have s0 := add_nonneg (size_nonneg q E) (thin_nonneg (injective Y H) (q + Ω) g E)
  obtain ⟨I, N, s, sz⟩ := exists_split_of (m := ⟨_, mul_nonneg c₂.le s0⟩) (y := (Y.all.cox H).form (((reach d + 1) * κ) • W)) am'
      ((dy (Nat.le_succ _)).mono (by simpa using (Y.all.rich H).nef.smul_mem p.le nef)) E fun k a j b => by
    replace a := dy (Nat.succ_le_succ (mem_range.1 a).le)
    replace b : (j : ℝ) ≤ reach d := mod_cast mem_range_succ_iff.1 b
    refine (tsum_hrank_le (w := (j * κ) • Ω) (c := (j : ℝ) • q + (k + 1) • ((reach d + 1) * κ) • W + g) (smul_nonneg (by positivity) pos) y0 m
      (broad.mono fun x => ?_) (by rw [Tests.Cox.form_g]; module) E).trans (ENNReal.ofReal_le_ofReal ((add_le_add ?_ ?_).trans (mul_add ..).ge))
    · have u : (reach d + 1) * κ ≤ 1 := by have := small (k := 1) le_add_self; push_cast at this; nlinarith only [this, rest, one]
      change g.1 x - max (Ω.1 x - W.1 x) 0 ≤ g.1 x + (reach d + 1) * κ * W.1 x - j * κ * Ω.1 x
      nlinarith only [u, rest, le_max_left (Ω.1 x - W.1 x) 0, le_max_right (Ω.1 x - W.1 x) 0, b, mul_nonneg p.le (show 0 ≤ Ω.1 x from pos x)]
    · exact row_le n (((Dom.of_abs (x := j) (y := reach d) n (by simpa using b)).add a).add dg).congr E
    have dom := ((Dom.of_abs (x := j) (y := reach d + 1) n (by simp; linarith only [b])).add
      (.of_abs (x := j * κ) (y := reach d + 2) nef (by rw [abs_of_nonneg (by positivity)]; nlinarith only [b, l, j.cast_nonneg (α := ℝ)]))).add a
    grw [← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..), ← loss_tw n' (dom.congr (by module) rfl), loss_eq, ← IsSize.le_total (isSize_lossAt ..), lossAt_tw]
    refine le_of_eq ?_; rw [Tests.Cox.form_g]; congr 1 <;> module
  have d₁ : Dom (Y.all.rich H) (M • (q + κ • Ω)) (q + Ω) := .of_nef n' <| by
    convert (Y.all.rich H).nef.smul_mem (sub_nonneg.2 big) n using 1; linear_combination (norm := module) e • Ω
  have d₂ : Dom (Y.all.rich H) (M • (q + Ω)) (q + κ • Ω) :=
    .of_le (x := 1) n' (.of_nef am'.nef (by convert (Y.all.rich H).nef.smul_mem (sub_nonneg.2 l) nef using 1; module)) big
  replace s := (s.change am'.nef n' big d₁ d₂ (q' := q) ((Dom.refl n).add (.zero ((Y.all.rich H).nef.smul_mem p.le nef))).congr).mono l₁
  refine ⟨I, N, { s with kills := s.kills.of_dvd ?_ }, ?_⟩
  · rw [← (Y.all.cox H).form_smul y0]
    refine Dvd.intro _ ((Y.all.cox H).form_sub (by rw [map_smul]; exact smul_nonneg (by simp) y0) ?_)
    rw [smul_smul, map_smul]; exact smul_le_of_le_one_left W0 ((le_mul_of_one_le_right (by positivity) one).trans (small (Nat.le_succ _)))
  grw [size_le am'.nef d₁, sz, ← l₂]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc, Nat.cast_succ]; rfl

end FormsAsCovers.Summit.Robustness.Hodge
