import Gln.GaussianModel.TensorProducts.Cycles.LatticesOfEachRank
import Gln.GaussianModel.TensorProducts.Cycles.Wall.Restriction
import Gln.GaussianModel.TensorProducts.Windows.Dual

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit Theory
open GaussianTensorProducts.Window (IsNear admissibleWindowData₂ after)

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R K : ι → ℝ} {𝒯 : Theory R P} {n j : ℕ} {U : ι → P → ℝ}
  {χ : ι → Test (Fin n) ℝ} {B : ι → Set P} {N m : ι → ℕ}

theorem Tuned.integral {M m ε} {φ : Test (Fin n) ℝ} (h : Tuned M m ε (j + 1) φ) (z : m ≠ 0) (pos : 0 ≤ ε) (lt : j < n) : ∫ u, φ u = 0 := by
  by_contra no
  obtain ⟨k, rfl, e⟩ := h 0 (by simpa)
  have := e ⟨j, lt⟩ (Pi.single ⟨j, lt⟩ 1) j.lt_succ_self <| by
    refine ⟨mem_lattice_one.2 fun k => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_⟩ <;> by_cases e : k = ⟨j, lt⟩ <;> simp [e, pos]
  exact z (Int.natAbs_eq_zero.2 (Int.abs_lt_one_iff.1 (mod_cast (by simpa using this : |(k : ℝ)| < 1))))

theorem after_add {c : Chain n} {x} {φ ψ : Test (Fin n) ℝ} (a : ∫ u, φ u = 0) (b : ∫ u, ψ u = 0) : after c x (φ + ψ) = after c x φ + after c x ψ := by
  rw [Window.after_eq a, Window.after_eq b, Window.after_eq (by simp [MeasureTheory.integral_add φ.integrable ψ.integrable, a, b])]
  simp only [map_add, MeasureTheory.integral_add (c.integrableOn_Ioi 1 x a) (c.integrableOn_Ioi 1 x b)]; ring

theorem bounded_gauge {c Q} (h : 𝒯.Probes c Q χ) (k) : Bounded R fun i => (χ i).gauge k := (h.level.bounded.pow k).mul (h.seminorm k)

theorem null_green {c : ι → P → Chain n} (h : Chains R c) (b : ∀ k, Bounded R fun i => (χ i).gauge k) (x : ι → P → ℝ) :
    𝒯.Null fun i => dv (fun p => (c i p).before 1 (x i p) (χ i)) + dv fun p => after (c i p) (x i p) (χ i) :=
  (Null.unit (fun i => h.unit i _) (h.size b)).congr fun i => by simp [after, divisor_sub₂]

theorem good_after {c Q x} (h : 𝒯.IsCut c Q x) (k : 𝒯.Probes c Q χ) : 𝒯.Good fun i p => after (c i p) (x i p) (χ i) :=
  (Actual.unit (fun i => h.chains.unit i _) (h.chains.size (bounded_gauge k))).good.sub (h.good_before k)

theorem Confined.add {ρ φ} (a : Confined R N ρ φ) (b : Confined R N ρ χ) : Confined R N ρ fun i => φ i + χ i where
  level i := Test.level_add_dvd (a.level i) (b.level i)
  seminorm k := ((a.seminorm k).add (b.seminorm k)).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun _ => Test.seminorm_add_le ..
  tail := let ⟨_, x, h⟩ := a.tail; let ⟨_, y, k⟩ := b.tail; ⟨_, x.add y, fun i u l => (abs_add_le ..).trans (add_le_add (h i u l) (k i u l))⟩

namespace Scene
variable (S : Scene 𝒯 n)

abbrev X (j : ℕ) (i : ι) : Loc P := test j (S.w j i) (S.x i) (S.E j i)

theorem slim_depth_div_two (j) : 𝒯.Slim fun i p => S.depth j i p / 2 := (S.slim_lattice_depth j).div_const (.const _) fun _ => zero_le_two

theorem isTest (le : j ≤ n) : 𝒯.IsTest (fun i p => S.depth j i p / 2) (S.X j) := (S.label le).isTest_test S.isCut.good (S.slim_depth_div_two j) (S.wall le)

theorem restrict (lt : j < n) : 𝒯.Null fun i =>
    cut (fun p => S.depth j i p / 2) * (S.X (j + 1) i - dv (fun p => (S.c i p).before 1 (S.x i p) (S.φ ⟨j, lt⟩ i)) * S.X j i) := by
  let l : Fin n := ⟨j, lt⟩
  obtain ⟨E, slim, e⟩ : ∃ E, 𝒯.Slim E ∧ ∀ i p, E i p = min (S.age (j + 1) i p) (S.depth j i p) := ⟨_, (S.slim_age_of_rank _).min (S.slim_lattice_depth j), fun _ _ => rfl⟩
  have le (i p) : E i p ≤ S.E j i p := (e i p).trans_le (min_le_min_right _ (S.age_anti j.le_succ))
  have le' (i p) (m : p ∈ 𝒯.good i) : E i p ≤ S.E (j + 1) i p := (e i p).trans_le (min_le_min_left _ (S.depth_mono m j.le_succ))
  have k := S.isBoundedTestFamily_of_confined (S.waves.confined l)
  obtain ⟨label, inner⟩ := S.null_before lt (l := l) j.lt_succ_self
  have trunc := (S.label lt).test_trunc ((S.label lt).of_le slim le') S.isCut.good (S.slim_depth_div_two j) (fun i p m => by
    have : S.depth j i p ≤ S.depth (j + 1) i p := S.depth_mono m j.le_succ
    have := (S.slim_lattice_depth j).nonneg i p m; rw [e, Scene.E]; grind) (j + 1)
  refine (trunc.add ((S.label lt.le).restrict (label.of_le slim le') (fun i p _ => le i p) S.isCut.good (S.isCut.good_before k) (S.slim_depth_div_two j)
    (inner.lower slim (by tame) le') ?_ (S.layer lt.le).null_stop (S.wall lt.le))).congr fun i => by simp only [X, S.w_succ lt]; ring
  obtain ⟨δ, d, mass⟩ := S.exists_mass l
  obtain ⟨K, b, small⟩ := exists_weight_bound₂ (S.isCut.sub slim) k.level k.seminorm
  have gap := (S.slim_E_of_rank j).sub slim fun i p _ => le i p
  have early := ((S.isCut.sub slim).null_before (θ := fun _ _ => 0) k (.const 1) ((S.negligible.add (b.mul_negligible S.negligible.sqrt)).max S.negligible) gap
    fun i p m z => by
      have pos := slim.nonneg i p m
      have no (s) (a : s < S.x i p - E i p) (u) (b : u ∈ (S.c i p).group 1 s) (big : S.floor i < |S.φ l i u|) : False := by
        obtain ⟨x, y⟩ := lt_min_iff.1 (sub_pos.1 z)
        have := ((S.exists_min_top_sub_le l).choose_spec.2 i p m).2 (max s (S.x i p - S.age j i p)) (max_lt (by linarith) (by linarith))
          (fun k l => (S.exists_isNear_mem_group m (pos.trans_lt x) (le_max_right ..) k l).imp fun _ => .imp_right And.left) s (by linarith) u b big
          (FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨u, b, rfl, (S.peak big).int⟩)
        refine (e i p).not_lt (lt_min (S.age_succ lt ▸ lt_min x (lt_of_lt_of_le (lt_min (y.trans_le (S.depth_le m lt.le)) ?_) this)) y)
        exact lt_sub_comm.1 (max_lt a (by linarith))
      have t : S.x i p - S.E j i p < S.x i p - E i p := by linarith
      have := small i p m _ (S.zero_le l i) _ le_rfl _ t fun s a u b k => (no s a u b k).elim
      rw [not_not.1 (mt (exists_lt_abs_of_heavy_ne_zero (S.off m l)) fun ⟨s, a, u, b, k⟩ => no s a u b k), abs_sub_comm] at this
      exact ⟨_, t, by simp, le_max_of_le_left this, fun s a u b k => (no s a u b (max_lt_iff.1 k).2).elim⟩).2
  have near : 𝒯.Near (fun i p => (S.c i p).before 1 (S.x i p) (S.φ l i) - S.θ l i p * E i p) fun i p => (S.c i p).before 1 (S.x i p - E i p) (S.φ l i) := by
    obtain ⟨Q, ε, q, z, size⟩ := slim.good.size
    refine ⟨_, d.abs.mul_bounded (q.add z.bounded), fun i p m => ?_⟩
    have pos := slim.nonneg i p m
    refine le_trans (b := |δ i| * E i p) ?_ (by
      rw [mul_assoc]; gcongr; simpa [abs_of_nonneg pos, abs_of_pos (majorant_pos p), add_mul] using size i p m)
    obtain o | z := pos.eq_or_lt
    · simp [← o]
    have z := z.trans_le (le' i p m)
    obtain ⟨t, deep, -⟩ := S.exists_deep m lt z
    exact abs_before_sub_le ((admissibleWindowData₂ n).simple deep).1 pos fun s a b =>
      (mass i p m s b (S.old m lt z j.lt_succ_self (by linarith [le' i p m]))).trans (le_abs_self _)
  refine (early.add ((Null.near near).mul_left (.cut gap))).congr fun i => ?_
  simp only [← Complex.ofReal_mul, complexDivisor_ofReal, divisor_sub₂, Complex.ofReal_zero, label_zero₂]; ring

theorem descend (lt : j < n) (h : 𝒯.NullOff B fun i => cut (fun p => S.depth j i p / 2) * S.X (j + 1) i) (level : ∀ i, (χ i).level ∣ N i)
    (gauge : ∀ k, Bounded R fun i => (χ i).gauge k) (tuned : ∀ i, Tuned (N i) (m i) (S.ε (j + 1) i) (j + 1) (χ i))
    (bad : ∀ i, ∀ p ∈ 𝒯.good i, (S.c i p).leg ∣ m i → p ∈ B i) (slim : 𝒯.Slim U) (le : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ S.depth (j + 1) i p / 2 ∧
      (S.w (j + 1) i p ≠ 0 → 0 < S.E (j + 1) i p → U i p ≤ |after (S.c i p) (S.x i p) (χ i)|)) : 𝒯.NullOff B fun i => cut (U i) * S.X (j + 1) i := by
  obtain ⟨k, C, down⟩ := (admissibleWindowData₂ n).descend
  have b : Bounded R fun i => 2 * |C * (1 + (χ i).gauge k)| := by bounded
  have s := slim.min ((S.slim_depth_div_two j).const_mul b (by intros; positivity))
  have a := ((S.isTest lt).mono s (fun _ => .test ..) fun i p m => min_le_of_left_le (le i p m).1).off (S.slim_depth_div_two j) h
    (.of_le_mul b fun i p m => (abs_of_nonneg (s.nonneg i p m)).trans_le (min_le_right ..))
  refine (a.add (((Lives.layer slim s).mul ((S.label lt).lives_test S.isCut.good (j + 1))).mono fun i p g ⟨ne, w, z⟩ => bad i p g ?_).off).congr fun i => by ring
  by_contra no
  obtain ⟨t, deep, -⟩ := S.exists_deep g lt z
  have := down deep (level i) fun ξ z => (tuned i ξ z).imp fun e ⟨x, y⟩ => ⟨by rwa [Int.natCast_dvd, x], fun l k => by
    simpa using y l _ (Nat.lt_succ_of_le k) (deep.patch l (Nat.lt_succ_of_le k)).1⟩
  refine ne (min_eq_left (((le_min ((le i p g).1.trans (half_le_self deep.pos.le)) ((le i p g).2 w z)).trans this).trans ?_)).symm
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) ((S.slim_lattice_depth j).nonneg i p g)).trans_eq (by ring)

theorem after_mul (lt : j < n) (h : 𝒯.NullOff B fun i => cut (fun p => S.depth j i p / 2) * S.X (j + 1) i) (level : ∀ i, (χ i).level ∣ N i)
    (k : 𝒯.Probes S.c S.Q χ) (tuned : ∀ i, Tuned (N i) (m i) (S.ε (j + 1) i) (j + 1) (χ i)) (pos : ∀ i ξ, 0 ≤ Test.mirror (χ i) ξ) (z : ∀ i, m i ≠ 0)
    (bad : ∀ i, ∀ p ∈ 𝒯.good i, (S.c i p).leg ∣ m i → p ∈ B i) :
    𝒯.NullOff B fun i => cut (fun p => S.depth (j + 1) i p / 2) * (dv (fun p => after (S.c i p) (S.x i p) (χ i)) * S.X (j + 1) i) :=
  have g := good_after S.isCut k
  have pos (i p) (_ : p ∈ 𝒯.good i) : 0 ≤ after (S.c i p) (S.x i p) (χ i) := Window.after_nonneg' ((tuned i).integral (z i) (S.nested.pos ..).le lt) (pos i)
  (S.isTest lt).off_mul g pos (S.descend lt h level (bounded_gauge k) tuned bad ((S.slim_depth_div_two _).min_good g pos) fun _ _ _ =>
    ⟨min_le_left .., fun _ _ => min_le_of_right_le (le_abs_self _)⟩)

theorem horocycle (z : ∀ l i, S.m l i ≠ 0) (bad : ∀ l i, ∀ p ∈ 𝒯.good i, (S.c i p).leg ∣ S.m l i → p ∈ B i) (lt : j < n) :
    𝒯.NullOff B fun i => cut (fun p => S.depth j i p / 2) * S.X (j + 1) i := by
  induction j with
  | zero => exact ((S.restrict lt).congr (by simp [X])).off
  | succ j ih =>
    let l : Fin n := ⟨j + 1, lt⟩
    have lt' := Nat.lt_of_succ_lt lt
    have a := S.waves.confined l
    obtain ⟨χ, b, h⟩ := S.waves.major l j.succ_pos
    have zero (i ξ) (e : Test.mirror (χ i) ξ = 0) : Test.mirror (S.φ l i) ξ = 0 := abs_nonpos_iff.1 (e ▸ (h i).2 ξ)
    have x := S.after_mul lt' (ih lt') b.level (S.isBoundedTestFamily_of_confined b) (h · |>.1) (fun i ξ => (abs_nonneg _).trans ((h i).2 ξ)) (z l) (bad l)
    have y := S.after_mul lt' (ih lt') (a.add b).level (S.isBoundedTestFamily_of_confined (a.add b)) (fun i ξ e => (h i).1 ξ fun o => e (by simp [o, zero i ξ o]))
      (fun i ξ => by simpa using neg_le_iff_add_nonneg.1 (neg_le_of_abs_le ((h i).2 ξ))) (z l) (bad l)
    refine ((x.sub y).add ((S.restrict lt).add ((null_green S.isCut.chains (bounded_gauge (S.isBoundedTestFamily_of_confined a)) S.x).mul (S.isTest lt').tame)).off).congr fun i => ?_
    have int {φ} (k : Tuned (S.M i) (S.m l i) (S.ε (j + 1) i) (j + 1) φ) := k.integral (z l i) (S.nested.pos ..).le lt'
    simp only [after_add (int fun ξ e => (h i).1 ξ (mt (zero i ξ) e)) (int (h i).1), divisor_add₂]; ring

end Scene
end GaussianTensorProducts.Cycle
