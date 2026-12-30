import Gln.GaussianModel.TensorProducts.Cycles.Horocycle
import Gln.GaussianModel.TensorProducts.Cycles.FullRankLattices
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit Theory Real Filter Topology Finset
open GaussianTensorProducts.Window (IsNear admissibleWindowData₂ after)
open scoped Matrix RealInnerProductSpace

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {n k : ℕ} {B : ι → Set P} {C σ : ℝ} {i : ι} {p : P}

theorem thetaSum_mirror (φ : Test (Fin n) ℝ) (h) : thetaSum (Test.mirror φ) h = (absDet h)⁻¹ * thetaSum φ (dualGL h) := by
  have := congrArg Complex.re (φ.toComplex.poisson_affine (dualGL h) 0)
  have s := ((Test.transform φ.toComplex).summable_affine h 0).of_norm
  simp only [add_zero, Test.toComplex_apply, ← Complex.ofReal_tsum, Complex.ofReal_re, absDet_dualGL, inv_inv, dualGL_dualGL, zero_dotProduct,
    AddChar.map_zero_eq_one, Circle.coe_one, one_smul, Complex.smul_re] at this s
  rw [thetaSum, thetaSum, this, Complex.re_tsum s, smul_eq_mul, inv_mul_cancel_left₀ (absDet_pos h).ne']; rfl

theorem dual_join (g : GL (Fin n) ℝ) (k) (t : Fin n → ℚ) : (finite ((dualGL (Chain.join g k)).1 *ᵥ rat t) ∈ lattice (Fin n) 1 ↔ ∀ i, ∃ m : ℤ, m = t i) ∧
    real ((dualGL (Chain.join g k)).1 *ᵥ rat t) = WithLp.toLp 2 ((fun i => (t i : ℝ)) ᵥ* g⁻¹.1) := by
  rw [show dualGL (Chain.join g k) = Chain.join ⟨g⁻¹.1ᵀ, g.1ᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    ⟨k⁻¹.1ᵀ, k.1ᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩ from rfl]
  exact ⟨by rw [Tube.int_join]; simp [ratToFinite_mem_lattice], by rw [← vec_real_finite (rat t), Chain.join_mulVec, real_vec, real_rat, ← Matrix.mulVec_transpose]⟩

theorem exists_density (j : Fin n) (last : j.1 + 1 = n) : ∃ ψ : Test (Fin n) ℝ, ψ.level = 1 ∧ (∀ ξ, 0 ≤ Test.mirror ψ ξ) ∧ (∀ ε ≤ 1 / 8, Tuned 1 1 ε n ψ) ∧
    ∀ C g k, IsStandard C g → thetaSum ψ (Chain.join g k) = |g.1.det|⁻¹ := by
  have pos : (0 : ℝ) < n := mod_cast j.pos
  let β : ContDiffBump (EuclideanSpace.single j (1 : ℝ)) := ⟨1 / (32 * n), 2 / (32 * n), by positivity, by gcongr; simp⟩
  obtain ⟨φ, level, e⟩ : ∃ φ : Test (Fin n) ℝ, φ.level = 1 ∧ ∀ ξ, (finite ξ ∈ lattice (Fin n) 1 → φ ξ = β (real ξ)) ∧ (finite ξ ∉ lattice (Fin n) 1 → φ ξ = 0) :=
    ⟨.cell (β.hasCompactSupport.toSchwartzMap β.contDiff) 0 1, by simp, fun ξ => by constructor <;> intro h <;> simp [Test.cell_apply, h]⟩
  have nonneg (ξ) : 0 ≤ φ ξ := (em _).elim (fun h => (e ξ).1 h ▸ β.nonneg) fun h => ((e ξ).2 h).ge
  have near {ξ} (z : φ ξ ≠ 0) : finite ξ ∈ lattice (Fin n) 1 ∧ 32 * n * ‖real ξ - EuclideanSpace.single j 1‖ ≤ 2 :=
    have i := not_imp_comm.1 (e ξ).2 z
    ⟨i, (le_div_iff₀' (by positivity)).1 (mem_ball_iff_norm.1 (β.support_eq.le (((e ξ).1 i).symm.trans_ne z))).le⟩
  have inner {v u : Euc (Fin n)} (a : 32 * n * ‖v - EuclideanSpace.single j 1‖ ≤ 2) (b : ‖u‖ ≤ n * 2) : |⟪v, u⟫ - u j| ≤ 1 / 8 := by
    have := abs_real_inner_le_norm (v - EuclideanSpace.single j 1) u
    simp only [inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at this
    grw [this, b]; linarith
  refine ⟨Test.mirror φ, Nat.dvd_one.1 (level ▸ φ.level_mirror_dvd), fun ξ => ?_, fun ε le ξ z => ?_, fun C g k s => ?_⟩
  · rw [Test.mirror_mirror]; linarith [nonneg ξ, nonneg (-ξ)]
  · have key {ξ} (z : φ ξ ≠ 0) {l u} (h : IsNear ε l u) : |⟪real ξ, real u⟫ - if l.1 + 1 = n then 1 else 0| < 1 := by
      simp only [show l.1 + 1 = n ↔ j = l by omega]
      exact (abs_sub_le _ (real u j) _).trans_lt (by linarith [inner (near z).2 (isNear_bounds h (by linarith)).2, h.high j (by omega)])
    obtain z | z : φ ξ ≠ 0 ∨ φ (-ξ) ≠ 0 := by contrapose! z; simp [Test.mirror_mirror, z]
    · exact ⟨1, rfl, fun l u _ h => by simpa using key z h⟩
    exact ⟨-1, rfl, fun l u _ h => by 
      rw [← abs_neg]; convert key z h using 2; rw [map_neg, inner_neg_left]; split <;> push_cast <;> ring⟩
  have int (t) := (dual_join g k t).1
  have re (t) := (dual_join g k t).2
  rw [thetaSum_mirror, thetaSum, tsum_eq_single (Pi.single j 1), (e _).1, β.one_of_mem_closedBall, mul_one, Chain.join, absDet_joinGL _ ⟨k, rfl⟩]
  · rw [mem_closedBall_iff_norm, re, show (fun i => ((Pi.single j 1 : Fin n → ℚ) i : ℝ)) = Pi.single j 1 by ext; simp [Pi.single_apply, apply_ite],
      Matrix.single_one_vecMul]
    exact (le_div_iff₀' (by positivity)).2 (s.last j last)
  · exact (int _).2 fun i => ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩
  refine fun t => not_imp_comm.1 fun z => funext fun l => ?_
  obtain ⟨m, x⟩ := (int t).1 (near z).1 l
  have col := norm_le_of_abs (v := WithLp.toLp 2 (g.1 · l)) (s.le · l)
  have dot (v : Fin n → ℝ) : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (g.1 · l)⟫ = (v ᵥ* g.1) l := by simp [PiLp.inner_apply, Matrix.vecMul, dotProduct, mul_comm]
  have a := inner (near z).2 col; have b := inner ((s.last j last).trans one_le_two) col
  rw [re, dot, Matrix.vecMul_vecMul, g.inv_mul, Matrix.vecMul_one, ← x, Rat.cast_intCast] at a
  rw [dot, ← Matrix.mul_apply_eq_vecMul, g.inv_mul, Matrix.one_apply] at b
  have : |m - if l = j then 1 else 0| < 1 := by
    simp only [abs_le, abs_lt, @eq_comm _ j] at a b ⊢; split_ifs at b ⊢ <;> constructor <;> rify <;> linarith
  simp [← x, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this), Pi.single_apply]

theorem Std.unique {c : Chain n} {τ} (h : Std c C σ) (z : densityTime c τ ≠ 0) (l : |τ| ≤ 3 / 5) : σ = τ :=
  eq_of_dwell h.dwell_pos.ne' z (by linarith [abs_sub σ τ, h.abs_le])

theorem abs_prod_sub_le {J : Type} {a b : J → ℝ} {K δ : ℝ} (x : ∀ j, |a j| ≤ K) (y : ∀ j, |b j| ≤ K) (z : ∀ j, |a j - b j| ≤ δ) (one : 1 ≤ K) (s : Finset J) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ #s * K ^ #s * δ := by
  induction s using cons_induction with
  | empty => simp
  | cons j s _ ih =>
    have := (abs_nonneg _).trans (z j)
    have le : |∏ j ∈ s, b j| ≤ K ^ (#s + 1) := by grw [abs_prod, prod_le_prod₀ (by simp) fun j _ => y j, prod_const, ← (#s).le_add_right 1]
    rw [prod_cons, prod_cons, card_cons, ← sub_add_sub_cancel _ (a j * ∏ j ∈ s, b j), ← mul_sub, ← sub_mul]
    grw [abs_add_le, abs_mul, abs_mul, ih, x j, z j, le]; exact le_of_eq (by push_cast; ring)

namespace Scene
variable (S : Scene 𝒯 n) (narrow : ∀ i, Narrow n C (S.ε n i))

def v (C : ℝ) (k : ℕ) (i : ι) (p : P) : ℂ := if 0 < S.E n i p then S.w n i p * (exp (Classical.epsilon (Std (S.c i p) C)) ^ k : ℝ) else 0

theorem v_eq (h : Std (S.c i p) C σ) (z : 0 < S.E n i p) : S.v C k i p = S.w n i p * (exp σ ^ k : ℝ) := by
  simp only [v, z, ↓reduceIte, (Classical.epsilon_spec ⟨σ, h⟩).unique h.dwell_pos.ne' (by linarith [h.abs_le])]

theorem E_top : S.E n i p ≤ S.top i p := by simp [E]

include narrow

theorem std (m : p ∈ 𝒯.good i) (z : 0 < S.E n i p) : ∃ σ, Std (S.c i p) C σ ∧ Set.Ico (S.x i p - S.E n i p) (S.x i p) ⊆ timesAt (S.c i p) σ :=
  (narrow i).of_cut (fun l => (S.exists_isNear_mem_group m (lt_min_iff.1 z).1 (sub_le_sub_left (min_le_left ..) _) l l.2).imp fun _ => .imp_right
    (isNear_mono ·.1 (S.ε_mono l.2 le_rfl i))) (off_of_level S.isCut.sharp (S.level.mem i) m).sharp (S.legs i p m (z.trans_le S.E_top)).2 (sub_lt_self _ z)

theorem E_eq (m : p ∈ 𝒯.good i) (h : Std (S.c i p) C σ) (top : 0 < S.top i p) (w : S.w n i p ≠ 0) : S.E n i p = min (densityTime (S.c i p) σ) (S.top i p) := by
  have e := h.finish_eq (S.legs i p m top).2 ▸ timesAt_eq (S.c i p) σ
  have pos := lt_min h.dwell_pos top
  have mem : S.x i p - min (densityTime (S.c i p) σ) (S.top i p) ∈ timesAt (S.c i p) σ := e ▸ ⟨sub_le_sub_left (min_le_left ..) _, sub_lt_self _ pos⟩
  have le := S.le_age m (sub_lt_self _ pos) (by simp) (fun l k => ⟨S.w_ne_zero.1 w l k, fun s a u b big =>
    FormsAsCovers.Graph.GraphBandOrders.points_eq (e.ge ⟨le_max_of_le_right (e.le mem).1, max_lt a (e.le mem).2⟩) mem ▸
      FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨u, b, rfl, (S.peak big).int⟩⟩) le_rfl
  have le : min (densityTime (S.c i p) σ) (S.top i p) ≤ S.E n i p := le_min (by linarith) (by simp)
  obtain ⟨τ, k, sub⟩ := S.std narrow m (pos.trans_le le)
  rw [k.unique h.dwell_pos.ne' (by linarith [h.abs_le]), e] at sub
  exact le.antisymm' (le_min (by linarith [(sub ⟨le_rfl, by linarith⟩).1]) S.E_top)

theorem exists_prod {y} (cut : 𝒯.IsCut S.c S.Q y) (k : ℕ) : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, (Std (S.c i p) C σ → 0 < S.top i p) →
    |σ| ≤ 3 / 5 → finish (S.c i p) σ ≤ y i p → ∀ t ∈ timesAt (S.c i p) σ, ‖S.v C k i p - ((∏ l, (S.c i p).mass 1 t (S.φ l i)) * exp σ ^ k : ℝ)‖ ≤ δ i := by
  have probes (l) := S.isBoundedTestFamily_of_confined (S.waves.confined l)
  choose K b h using fun l => exists_weight_bound₂ cut (probes l).level (probes l).seminorm
  have size (l) := (probes l).seminorm 0
  have floor := S.negligible
  obtain ⟨δ, d, small⟩ : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, 0 ≤ δ i ∧ ∀ l, S.floor i + K l i * √(S.floor i) ≤ δ i :=
    ⟨fun i => ∑ l, |S.floor i + K l i * √(S.floor i)|, by bounded, fun i => ⟨by positivity, fun l =>
      (le_abs_self _).trans (single_le_sum (f := fun l => |S.floor i + K l i * √(S.floor i)|) (by simp) (mem_univ l))⟩⟩
  obtain ⟨A, a, one, large⟩ := (wide_bounded.and ((wide_ge (.const 1)).and (eventually_all.2 fun l => wide_ge ((size l).add ((b l).mul (size l).sqrt))))).exists
  refine ⟨fun i => n * (A i + δ i) ^ n * δ i * exp 1 ^ k, by bounded, fun i p m σ top near late t mem => ?_⟩
  have lt := ((timesAt_eq _ σ).le mem).2
  have old (l δ) (s) (k : s ∈ timesAt (S.c i p) σ) (z : S.floor i ≤ δ) : Entered (S.c i p) (finish (S.c i p) σ) δ (S.φ l i) s := fun s' a u b big =>
    have e := timesAt_eq (S.c i p) σ
    FormsAsCovers.Graph.GraphBandOrders.points_eq (e.ge ⟨le_max_of_le_right (e.le k).1, max_lt a (e.le k).2⟩) k ▸
      FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨u, b, rfl, (S.peak (z.trans_lt big)).int⟩
  have close (l) := (h l i p m _ (S.zero_le l i) _ late t lt (old l _ t mem le_rfl)).trans ((small i).2 l)
  have bound (l) : |(S.c i p).mass 1 t (S.φ l i)| ≤ A i := by
    have le (u) : |S.φ l i u| ≤ _ := (S.φ l i).norm_le_seminorm 0 u
    have := (h l i p m _ (le 0) _ late t lt fun _ _ u _ k => absurd (le u) k.not_ge).trans (large l i)
    rwa [not_not.1 (mt (exists_lt_abs_of_heavy_ne_zero (S.off m l)) fun ⟨_, _, u, _, k⟩ => k.not_ge (le u)), sub_zero] at this
  suffices S.v C k i p = ((∏ l, heavy (S.c i p) (finish (S.c i p) σ) (S.floor i) (S.φ l i)) * exp σ ^ k : ℝ) by
    have le := abs_prod_sub_le (K := A i + δ i) (fun l => le_add_of_le_of_nonneg (bound l) (small i).1) (fun l => by have := bound l; have := close l; grind)
      close (le_add_of_le_of_nonneg (one i) (small i).1) univ
    rw [this, ← Complex.ofReal_sub, Complex.norm_real, ← sub_mul, norm_mul, norm_sub_rev, norm_pow, norm_of_nonneg (exp_pos _).le]
    rw [card_fin] at le
    exact mul_le_mul le (by gcongr; grind) (by positivity) ((abs_nonneg _).trans le)
  have dwell : densityTime (S.c i p) σ ≠ 0 := FormsAsCovers.Graph.GraphBandOrders.densityTime_ne_zero.2 ⟨t, mem⟩
  by_cases std : Std (S.c i p) C σ
  · rw [std.finish_eq (S.legs i p m (top std)).2, Complex.ofReal_mul, show (∏ l, heavy (S.c i p) (S.x i p) (S.floor i) (S.φ l i) : ℝ) = S.w n i p by simp [w, θ]]
    by_cases z : S.w n i p = 0
    · simp [v, z]
    exact S.v_eq std (S.E_eq narrow m std (top std) z ▸ lt_min std.dwell_pos (top std))
  rw [show S.v C k i p = 0 from ite_eq_right_iff.2 fun z => let ⟨_, k, _⟩ := S.std narrow m z; (std (k.unique dwell near ▸ k)).elim, eq_comm, Complex.ofReal_eq_zero]
  refine mul_eq_zero_of_left (by_contra fun z => std ((narrow i).of_mem (fun l => ?_) mem (by grind))) _
  suffices ∃ u ∈ (S.c i p).group 1 t, IsNear (S.ε (l + 1) i) l u from this.imp fun _ => .imp_right (isNear_mono · (S.ε_mono l.2 le_rfl i))
  induction l using WellFoundedLT.induction with | _ l ih
  obtain ⟨s, a, u, b, big⟩ := exists_lt_abs_of_heavy_ne_zero (S.off m l) (prod_ne_zero_iff.1 z l (mem_univ l))
  exact (S.exists_near m (cut.clean.elim fun _ h => (h.2.2 i p m _ ((max_lt lt a).trans_le late)).1) ih b big (old l _ t mem le_rfl s a u b big)).imp fun _ =>
    .imp_right (isNear_mono ·.1 (by linarith [S.nested.pos (l + 1) i]))

omit narrow in
theorem of_w {w} (l : 𝒯.Label (S.E n) w) (e : ∀ i, ∀ p ∈ 𝒯.good i, 0 < S.E n i p → w i p = S.v C k i p) {Z} (t : 𝒯.Tame Z)
    (h : 𝒯.NullOff B fun i => Z i * test n (w i) (S.x i) (S.E n i)) :
    𝒯.Label (S.E n) (S.v C k) ∧ 𝒯.NullOff B fun i => Z i * test n (S.v C k i) (S.x i) (S.E n i) :=
  ⟨l.congr e, h.congr_null ((((S.slim_E_of_rank n).null_test (w := fun i p => w i p - S.v C k i p) S.isCut.good .zero (fun i p m z => by simp [e i p m z]) n).mul_left t).congr
    fun i => by rw [test_sub, mul_sub])⟩

theorem kills (pos : 0 < n) (z : ∀ l i, S.m l i ≠ 0) (bad : ∀ l i, ∀ p ∈ 𝒯.good i, (S.c i p).leg ∣ S.m l i → p ∈ B i) :
    𝒯.Label (S.E n) (S.v C 1) ∧ 𝒯.NullOff B fun i => cut (fun p => S.top i p / 2) * dv (S.x i) * test n (S.v C 1 i) (S.x i) (S.E n i) := by
  obtain ⟨j, e⟩ := Nat.exists_add_one_eq.2 pos
  obtain ⟨ψ, level, nonneg, tuned, theta⟩ := exists_density ⟨j, e.le⟩ e
  have probes : 𝒯.Probes S.c S.Q fun _ => ψ := by
    refine ⟨⟨.const _, fun i => level_of_dvd S.isCut.sharp (S.level.mem i) (by simp [level])⟩, fun _ => .const _, ?_⟩
    refine (exists_negligible (Q := fun i δ => ∀ u, S.Q i ≤ ψ.level * ‖real u‖ + 1 → |ψ u| ≤ δ) (by grind) fun K => ⟨ψ.seminorm K, fun i u l => ?_⟩).imp
      fun _ => .imp_right And.right
    have := big_pos (R i)
    rw [level, Nat.cast_one] at l
    exact (le_div_iff₀' (by positivity)).2 (le_trans (by rw [norm_eq_abs]; gcongr; linarith [S.wide i, n.cast_nonneg (α := ℝ)]) (ψ.le_seminorm K u))
  obtain ⟨label, null⟩ := S.isCut.null_before (θ := fun i p => (S.c i p).mass 1 (S.x i p - S.E n i p) ψ) probes (.const 1) .zero (S.slim_E_of_rank n) fun i p m z =>
    let ⟨σ, _, sub⟩ := S.std narrow m z
    have lt := sub_lt_self (S.x i p) z
    ⟨_, lt, by simp, by simp, fun s a u b k => nsmul_mem (FormsAsCovers.Graph.GraphBandOrders.points_eq (sub ⟨le_max_right s _, max_lt a lt⟩) (sub ⟨le_rfl, lt⟩) ▸
      FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨u, b, rfl, by simpa [level] using ψ.hasLevel.2 (abs_pos.1 k)⟩) _⟩
  have off := S.after_mul (N := fun _ => 1) (m := fun _ => 1) e.le (S.horocycle z bad e.le) (fun _ => level.dvd) probes
    (fun i => e ▸ tuned _ ((S.ε_le le_rfl i).trans (S.η_le i).2.2)) (fun _ => nonneg) (by simp) fun i p m d => ((S.off m ⟨j, e.le⟩).leg (d.trans (one_dvd _))).elim
  simp only [e, depth_top] at off
  have g := S.isCut.good; have slim := S.slim_E_of_rank n; have top := S.slim
  refine S.of_w ((S.label le_rfl).mul label) (fun i p m z => ?_) (by tame) ?_
  · obtain ⟨σ, std, sub⟩ := S.std narrow m z
    obtain ⟨q, pos⟩ := S.isCut.sharp.pos i p m
    rw [S.v_eq std z]
    obtain ⟨g, a, rfl, s, mem, span⟩ := std
    obtain ⟨k, at'⟩ := exists_at pos (FormsAsCovers.Graph.GraphBandOrders.stays_join mem.1 mem.2.1 span)
    rw [← (at'.hasSum_mass pos (Tube.position_join ▸ sub ⟨le_rfl, sub_lt_self _ z⟩) level.dvd (Tube.one_away pos)).tsum_eq, ← thetaSum, theta C g k a,
      pow_one, exp_neg, exp_log (abs_pos.2 g.det_ne_zero)]
  generalize hθ : (fun i p => ((S.c i p).mass 1 (S.x i p - S.E n i p) ψ : ℂ)) = θ at label
  simp only [fun i p => congrFun₂ hθ i p] at null ⊢
  have a : 𝒯.Null fun i => cut (S.E n i) * (lab (S.w n i) * dv (fun p => (S.c i p).before 1 (S.x i p) ψ) - lab (fun p => S.w n i p * θ i p) * dv (S.x i)) :=
    ((S.label le_rfl).mul_null null fun i p _ s l => by simp [cut, l.not_gt]).congr fun i => by rw [label_mul₃]; ring
  have abs (w : ι → P → ℂ) := Null.null_dvc_sub_dvc (𝒯 := 𝒯) (w := fun i p => w i p * max (S.E n i p) 0) (w' := fun i p => w i p * S.E n i p)
    fun i p m => by rw [max_eq_left (slim.nonneg i p m)]
  have b := ((a.integ slim).sub ((abs (S.w n)).mul (.dv (S.isCut.good_before probes)))).add ((abs fun i p => S.w n i p * θ i p).mul (.dv g))
  have x : 𝒯.Tame fun i => dv (S.x i) - dv (S.E n i) := by tame
  refine ((((((null_green S.isCut.chains (bounded_gauge probes) S.x).mul ((S.label le_rfl).lives_test g n).tame).sub (a.mul (.theta (.dv g) x n))).sub
    (b.mul (.rest (.dv g) x n))).times fun i => cut fun p => S.top i p / 2).off.sub off).congr fun i => ?_
  rw [mul_sub (cut _), map_sub, ← mul_assoc (cut (S.E n i)), ← mul_assoc (cut (S.E n i)), integral_mul_divisor _ _ (.mul (.cut _) (.lab _)), integral_mul_divisor _ _ (.mul (.cut _) (.lab _)),
    integral_cut_mul_label, integral_cut_mul_label, X, test, test]
  ring

end Scene
end GaussianTensorProducts.Cycle
