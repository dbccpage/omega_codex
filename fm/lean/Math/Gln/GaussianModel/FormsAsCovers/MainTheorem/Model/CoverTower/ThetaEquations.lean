import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.ProfileEquations
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace FormsAsCovers.Cover.GraphMeasures
open GaussianFoundations FormsAsCovers.Period FormsAsCovers.Period.Delay FormsAsCovers.Powers.Bands FormsAsCovers.Close Link Real Filter Topology MeasureTheory
open GaussianFoundations.Zeros (flowTestFunctions Spectrum)
open Grand (HasField Fld fdeg)
open FormsAsCovers.Period.Fast (incl)
open scoped Matrix.Norms.Frobenius
open Rules (mass comass mass_smul comass_smul mass_shift comass_shift)

variable {Z Y : Flow} {L₀ : Lin} [World L₀] {C : Rules.Square L₀ Z} [C.Wide] {C' : Rules.Square L₀ Y} [C'.Wide] {S : Subgroup Z} {ε q : ℝ} {f A : Z → ℝ}

def cancel (q x : ℝ) (f : Z → ℝ) : Z → ℝ := f + -q • slide x f

theorem cancel_mem {θ'} (u : IsTheta C (f + θ')) (u' : IsTheta C θ') (q0 : 0 < q) : cancel q (-(2 * log q)) (cancel q (2 * log q) f) ∈ balanced C := by
  have step {θ θ'} (u : IsTheta C θ) (u' : IsTheta C θ') (x) : ∃ φ φ', IsTheta C φ ∧ IsTheta C φ' ∧ φ - φ' = θ - θ' + -q • slide x (θ - θ') ∧
      mass φ' - mass φ = (1 - q * exp (-x / 2)) * (mass θ' - mass θ) ∧ comass φ' - comass φ = (1 - q * (exp (-x / 2) * exp x)) * (comass θ' - comass θ) := by
    have v := (u.slide x).smul q0.le; have v' := (u'.slide x).smul q0.le
    refine ⟨_, _, u.add v', u'.add v, by rw [map_sub]; module, ?_⟩
    simp only [degrees_add u.integrable v'.integrable, degrees_add u'.integrable v.integrable]
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, Z.exp_real]; constructor <;> ring
  obtain ⟨φ, φ', v, v', e, m, -⟩ := step u u' (2 * log q)
  obtain ⟨ψ, ψ', w, w', e', m', n⟩ := step v v' (-(2 * log q))
  rw [show -(2 * log q) / 2 = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at m
  rw [← exp_add, show - -(2 * log q) / 2 + -(2 * log q) = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at n
  rw [m, mul_zero] at m'
  exact ⟨ψ, ψ', ⟨w, w', sub_eq_zero.1 m', sub_eq_zero.1 n⟩, by rw [e', e, add_sub_cancel_right]; rfl⟩

theorem exists_test_on (half : IsHalf S) (c : Continuous A) (k : HasCompactSupport A) (out : ∀ u ∉ S, A u = 0) (p : 0 < ε) :
    ∃ P ∈ flowTestFunctions Z, (∀ u ∉ S, P u = 0) ∧ Bound 0 ε (P - A) := by
  obtain ⟨r, l⟩ := (k.image Z.continuous_pos).bddAbove
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (exp ((r + 1) / 2))
  have sub : tsupport A ⊆ Z.pos ⁻¹' .Iio (r + 1) := fun z m => (l ⟨z, m, rfl⟩).trans_lt (lt_add_one r)
  obtain ⟨B, b, sub', near⟩ := Zeros.flowTestFunctions.dense c k isOpen_Iio sub d
  have close : Bound 0 ε (B - A) := fun z => by
    by_cases m : Z.pos z < r + 1
    · rw [show (0 - 1 / 2) * Z.pos z = -(Z.pos z / 2) by ring, exp_neg, le_mul_inv_iff₀ (exp_pos _)]
      grw [show |(B - A) z| ≤ δ from abs_le.2 (by constructor <;> simp only [Pi.sub_apply] <;> linarith [near z]), m]; linarith
    simp only [Pi.sub_apply, image_eq_zero_of_notMem_tsupport (mt (@sub z) m), image_eq_zero_of_notMem_tsupport (mt (@sub' z) m), sub_self, abs_zero]; positivity
  obtain ⟨s, inside⟩ := exists_inside (Zeros.flowTestFunctions.compact b)
  let one : ContDiffBump (0 : ℝ) := ⟨|s| + 1, |s| + 2, by positivity, by linarith⟩
  refine ⟨_, Zeros.flowTestFunctions.mul b (half.lift_mem one.contDiff one.hasCompactSupport), fun u m => by simp [lift_apply, m], fun u => le_trans ?_ (close u)⟩
  obtain m | m := (em (u ∈ S)).symm
  · simp [lift_apply, m, out u m]
  obtain l | l := lt_or_ge s |Z.pos u|
  · simp [inside u l]
  · simp [lift_apply, m, one.one_of_mem_closedBall (x := -Z.pos u) (by simp [one]; linarith [le_abs_self s])]

variable [Zeros.Riemann] {M : Spectrum Z} {M' : Spectrum Y} (G : M.Gives C.energy) (G' : M'.Gives C'.energy) (half : IsHalf S) (ρ : Y →ₜ* Z)
  (pos : ∀ y, Z.pos (ρ y) = Y.pos y) (real : ∀ t, ρ (Y.real t) = Z.real t)
include G G' half pos real

theorem exists_common {P} (a : P ∈ flowTestFunctions Z) (out : ∀ u ∉ S, P u = 0) (e : 0 < ε) : ∃ f, (∃ θ, IsTheta C (f + θ) ∧ IsTheta C θ) ∧
    (∃ θ, IsTheta C' (f ∘ ρ + θ) ∧ IsTheta C' θ) ∧ (∀ u ∉ S, f u = 0) ∧ Bound (1 / 4) ε (f - P) ∧ ∀ c ≥ -2, ∃ M, Bound c M f := by
  have a' : P ∘ ρ ∈ flowTestFunctions Y := by
    refine (Submodule.span_le.2 ?_ : flowTestFunctions Z ≤ (flowTestFunctions Y).comap (.funLeft ℝ ℝ ρ)) a
    rintro _ ⟨φ, σ, M, d, k, rfl⟩
    exact Submodule.subset_span ⟨φ, ⟨σ.ι, σ.hom.comp ρ, σ.continuous.comp ρ.2, fun _ => by simp [σ.unitary], fun _ => by simp [real, σ.real]⟩, M, d, k,
      funext fun y => congrArg (φ · * _) (pos y)⟩
  choose B bound using Delay.exists_bound a
  obtain ⟨⟨F, few⟩, F', few'⟩ := And.intro (Zeros.flowTestFunctions.finite a) (Zeros.flowTestFunctions.finite a')
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (B (1 / 4))
  obtain ⟨K, k⟩ : ∃ K : ℝ, 2 ≤ K := ⟨_, le_rfl⟩
  obtain ⟨δ, d, prod⟩ := exists_product (one_le_two.trans k) p
  obtain ⟨s, h, sum, le, kill, kill'⟩ : ∃ (s : Finset ℝ) (h : ℕ → ℝ), Summable (h · ^ 2) ∧ ∑' n, h n ^ 2 ≤ δ ∧
      (∀ χ ∈ F, ∀ t ∉ s, M.m χ t ≠ 0 → ∃ n, cos (t * h n) = 0) ∧ ∀ χ ∈ F', ∀ t ∉ s, M'.m χ t ≠ 0 → ∃ n, cos (t * h n) = 0 := by
    obtain ⟨⟨s, h, sum, le, kill⟩, s', h', sum', le', kill'⟩ := And.intro (exists_steps M F (half_pos d)) (exists_steps M' F' (half_pos d))
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ ℕ) := inferInstance
    have := e.hasSum_iff.2 (HasSum.sum (f := (Sum.elim h h' · ^ 2)) sum.hasSum sum'.hasSum)
    exact ⟨s ∪ s', Sum.elim h h' ∘ e, this.summable, this.tsum_eq.trans_le (by linarith),
      fun χ m t o z => let ⟨n, k⟩ := kill χ m t (Finset.notMem_union.1 o).1 z; ⟨e.symm (.inl n), by simpa⟩,
      fun χ m t o z => let ⟨n, k⟩ := kill' χ m t (Finset.notMem_union.1 o).2 z; ⟨e.symm (.inr n), by simpa⟩⟩
  obtain ⟨κ, late, zero, near, size⟩ := prod s h sum le
  have make {Z : Flow} {C : Rules.Square L₀ Z} [C.Wide] {M : Spectrum Z} (G : M.Gives C.energy) {P} (a : P ∈ flowTestFunctions Z) {F : Finset _}
      (few : ∀ σ : Zeros.URep Z, σ.Irreducible → σ.char ∉ F → ∀ s, σ.hat s P = 0) (kill : ∀ χ ∈ F, ∀ t ∉ s, M.m χ t ≠ 0 → ∃ n, cos (t * h n) = 0) :
      ∃ f, TestApproximation M (fun n => act (κ n) P) f ∧ ∀ c ≥ -K, ∃ M, ∀ n, Bound c M (act (κ n) P) := by
    choose B bound using Delay.exists_bound a
    have all (c) (l : c ≥ -K) : ∃ M, ∀ n, Bound c M (act (κ n) P) := let ⟨C, _, b⟩ := size c l
      ⟨_, fun n => bound c _ C fun t => (b n t).1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans (b n t).1) (by simp [sq_nonneg]))⟩
    obtain ⟨C, D, b⟩ := size 0 (by linarith)
    have step (n z) : ‖(act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)‖ ≤ h n ^ 2 * D * B 0 := by
      rw [norm_div, norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)]; simpa using bound 0 _ _ (b n · |>.2) z
    replace sum := (sum.mul_right D).mul_right (B 0)
    have cont (n) := Zeros.flowTestFunctions.continuous (act_mem a (κ n))
    refine ⟨fun z => (∑' n, (act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)) * exp ((0 - 1 / 2) * Z.pos z) + act (κ 0) P z,
      ⟨fun _ => act_mem a _, ((continuous_tsum (fun n => ((cont _).sub (cont _)).div (by fun_prop) (by simp)) sum step).mul (by fun_prop)).add (cont 0), fun z => ?_,
        fun l => all _ (by linarith [abs_le.1 l]), exists_summable G (K := C) a fun n σ t => ?_, fun σ t i n => ?_⟩, all⟩
    · refine (((sum.of_norm_bounded (step · z)).hasSum.tendsto_sum_nat.mul_const _).add_const _).congr fun n => ?_
      rw [← Finset.sum_div, Finset.sum_range_sub fun n => act (κ n) P z]; simp
    · rw [hat_act a, norm_smul]; gcongr; simpa using (b n (-t)).1
    · simp only [hat_act a]
      by_cases m : σ.char ∈ F
      · exact (zero t ((em _).imp_right (kill _ m t · n))).mono fun _ z => by rw [z, zero_smul]
      · exact .of_forall fun _ => by rw [few σ i m, smul_zero]
  have theta {Z : Flow} {C : Rules.Square L₀ Z} [C.Wide] {M : Spectrum Z} (G : M.Gives C.energy) {P f} (a : P ∈ flowTestFunctions Z) (h : TestApproximation M (fun n => act (κ n) P) f)
      (bound : ∀ c ≥ -K, ∃ M, ∀ n, Bound c M (act (κ n) P)) : ∃ θ, IsTheta C (f + θ) ∧ IsTheta C θ := by
    obtain ⟨r, inside⟩ := exists_inside (Zeros.flowTestFunctions.compact a)
    have start : Starts (-r - 1) P := fun u l => inside u (by linarith [neg_le_abs (Z.pos u)])
    obtain ⟨B, θ, u, b, le⟩ := exists_cover G h.1 (fun n => start.act (late n)) (bound (-2) (by linarith)).choose_spec
    exact ⟨θ, (h.add b).isTheta G fun n z => neg_le_iff_add_nonneg'.1 ((neg_le_abs _).trans (le n z)), u⟩
  obtain ⟨⟨f, x, all⟩, f', y, all'⟩ := And.intro (make G a few kill) (make G' a' few' kill')
  have same n : act (κ n) (P ∘ ρ) = act (κ n) P ∘ ρ ∧ ∀ u ∉ S, act (κ n) P u = 0 := by
    induction κ n using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ x y => simp +contextual [x.1, y.1, x.2, y.2, Pi.add_comp]
    | single x c => exact ⟨funext fun _ => by simp [slide_apply, real], fun u m => by
      simp [slide_apply, out _ (mt (mul_mem_cancel_right (Graph.Base.real_mem half.1 (-x))).1 m)]⟩
  obtain rfl : f' = f ∘ ρ := funext fun z => tendsto_nhds_unique (y.3 z) (by simpa only [(same _).1] using! x.3 (ρ z))
  exact ⟨f, theta G a x all, theta G' a' y all', fun z m => tendsto_nhds_unique (x.3 z) (by simp [(same _).2 z m]),
    bound_limit (A := fun n => act (κ n) P - P) (fun z => (x.3 z).sub_const _) fun n => by simpa using (bound _ _ _ (near n)).mono (M' := ε) (by linarith),
    fun c l => (all c (by linarith)).imp fun _ => bound_limit x.3⟩

theorem exists_balanced_both (c : Continuous A) (k : HasCompactSupport A) (out : ∀ u ∉ S, A u = 0) (p : 0 < ε) : ∃ f ∈ balanced C, f ∘ ρ ∈ balanced C' ∧
    (∀ u ∉ S, f u = 0) ∧ (∀ c ≥ -2, ∃ M, Bound c M f) ∧ ∀ z, |f z - A z| ≤ ε * (exp (-Z.pos z / 4) + exp (-Z.pos z / 2)) := by
  obtain ⟨P, a, out, close⟩ := exists_test_on half c k out (half_pos p)
  obtain ⟨f, ⟨_, u, u'⟩, ⟨_, v, v'⟩, out, near, bound⟩ := exists_common G G' half ρ pos real a out p
  obtain ⟨M, b⟩ := bound 0 (by simp)
  obtain ⟨q, q0, q1, small⟩ : ∃ q > 0, q ≤ 1 ∧ 3 * M * q ≤ ε / 2 :=
    let ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (3 * M); ⟨min 1 δ, by positivity, by simp, by have := b.nonneg; grw [min_le_right, l]⟩
  have comp x (f : Z → ℝ) : cancel q x f ∘ ρ = cancel q x (f ∘ ρ) := funext fun _ => by simp [cancel, slide_apply, real]
  have off x {f : Z → ℝ} (h : ∀ u ∉ S, f u = 0) (u) (m : u ∉ S) : cancel q x f u = 0 := by
    simp [cancel, slide_apply, h u m, h _ (mt (mul_mem_cancel_right (Graph.Base.real_mem half.1 (-x))).1 m)]
  have grow x {f : Z → ℝ} {c} : (∃ M, Bound c M f) → ∃ M, Bound c M (cancel q x f) := fun ⟨_, b⟩ => ⟨_, b.add ((b.slide x).smul _)⟩
  refine ⟨_, cancel_mem u u' q0, by simpa only [comp] using cancel_mem v v' q0, off _ (off _ out), fun c l => grow _ (grow _ (bound c l)), fun z => ?_⟩
  have b₁ := (b.slide (2 * log q)).smul (-q)
  have b₂ := ((close.add b₁).add (((b.add b₁).slide (-(2 * log q))).smul (-q))).mono (M' := ε) (by
    simp only [zero_mul, neg_zero, exp_zero, abs_neg, abs_of_pos q0]; linarith [mul_le_mul_of_nonneg_left q1 (mul_nonneg q0.le b.nonneg)])
  refine le_of_eq_of_le (congrArg _ ?_) (((abs_add_le ..).trans (add_le_add (near z) (b₂ z))).trans_eq (by ring_nf))
  simp only [cancel, Pi.add_apply, Pi.sub_apply]; abel

end FormsAsCovers.Cover.GraphMeasures

namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures Filter Topology NumberField Real

variable {Y : GaussianFoundations.Flow}

def Moderate (ν : (Y → ℝ) →ₗ[ℝ] ℝ) : Prop := ∃ C, ∀ θ ∈ mild Y, ∀ ε ≥ 0, (∀ y, |θ y| ≤ ε * (exp (3 / 4 * Y.pos y) + exp (Y.pos y / 2))) → |ν θ| ≤ C * ε

theorem Lies.moderate {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [RankOne n] {P : Type} {c : P → Chain n}
    {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} (h : Lies c τ) (p) : Moderate (τ p) := by
  obtain ⟨C, sum⟩ := ((Link.summable_exp (h.fixed p) (a := 1 / 4) (by simp) (by norm_num)).add (Link.summable_exp (h.fixed p) (a := 1 / 2) (by simp) (by norm_num))).mul_left (fdeg n : ℝ)
  refine ⟨C, fun θ m ε z l => ?_⟩
  obtain ⟨M, _, k⟩ := exists_mild m
  let W (t) := min (ε * (exp (3 / 4 * t) + exp (t / 2))) (M * exp (t / 2 - |t|))
  have mem : W ∘ Y.pos ∈ mild Y := ⟨M, fun y => (abs_of_nonneg (show 0 ≤ min _ _ by positivity)).trans_le (min_le_right ..)⟩
  refine (h.abs_le mem fun y => le_min (l y) (k y)).trans ((h.plain p (by fun_prop) mem).trans_le
    ((le_norm_self _).trans (tsum_of_norm_bounded (f := fun σ => graph (c p) σ * turn n W σ) (sum.mul_right ε) fun σ => ?_)))
  have := graph_nonneg (c p) σ
  grw [turn, norm_of_nonneg (by positivity), show W (-σ) ≤ _ from min_le_left .., show 1 / 4 * σ = σ + 3 / 4 * -σ by ring, show 1 / 2 * σ = σ + -σ / 2 by ring, exp_add, exp_add]
  exact le_of_eq (by ring)

theorem exists_detects {A : Set (Y → ℝ)} (h : ∀ ψ, Profile ψ → ∀ ε > 0, ∃ θ ∈ A, θ ∈ mild Y ∧ ∀ y, |θ y - ψ y| ≤ ε * (exp (3 / 4 * Y.pos y) + exp (Y.pos y / 2))) :
    ∃ s ⊆ A, s.Countable ∧ ∀ ν, Moderate ν → (∀ θ ∈ s, ν θ = 0) → ∀ θ ∈ mild Y, Continuous θ → ν θ = 0 := by
  obtain ⟨χ, prof, dense⟩ := GraphMeasures.exists_dense Y
  choose s mem tame near using fun i : _ × ℕ => h _ (prof i.1) _ (Nat.one_div_pos_of_nat (n := i.2))
  refine ⟨_, Set.range_subset_iff.2 mem, Set.countable_range s, fun ν ⟨C, le⟩ zero => ?_⟩
  suffices key : ∀ θ ∈ mild Y, Continuous θ → 0 ≤ θ → ν θ = 0 from fun θ m c => by
    have k : |θ| ∈ mild Y := mild_of_le m (by simp)
    simpa [key _ k c.abs (abs_nonneg θ)] using key _ (sub_mem k m) (c.abs.sub c) (sub_nonneg.2 (le_abs_self θ))
  refine fun θ m c pos => abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ p => ?_)
  obtain ⟨⟨ε, e, small⟩, M, z, l⟩ := And.intro (exists_pos_mul_lt p (C * 3)) (exists_mild m)
  obtain ⟨r, big⟩ := ((tendsto_exp_neg_atTop_nhds_zero.const_mul M).eventually_le_const (u := ε) (by simpa)).exists
  have out {y} (k : r < |Y.pos y|) : max (θ y - ε * exp (Y.pos y / 2)) 0 = 0 := max_eq_right <| sub_nonpos.2 <| by
    grw [le_of_abs_le (l y), ← big, mul_assoc, ← exp_add, ← k, neg_add_eq_sub]
  obtain ⟨⟨i, under⟩, j, tiny⟩ := And.intro (dense (ψ := fun y => max (θ y - ε * exp (Y.pos y / 2)) 0) ⟨fun _ => le_max_right .., by fun_prop,
    .intro (Y.isCompact_setOf_pos_mem_Icc (-r) r) fun y k => out (not_le.1 fun l => k (abs_le.1 l))⟩ (ε * exp (-r / 2)) (by positivity)) (exists_nat_one_div_lt e)
  rw [← sub_zero (ν θ), ← zero _ ⟨(i, j), rfl⟩, ← map_sub]
  refine (le _ (sub_mem m (tame _)) (3 * ε) (by positivity) fun y => ?_).trans (by linarith)
  have a := abs_le.1 ((near (i, j) y).trans (mul_le_mul_of_nonneg_right tiny.le (by positivity)))
  have x := mul_pos e (exp_pos (3 / 4 * Y.pos y)); have w := mul_pos e (exp_pos (Y.pos y / 2)); have o : 0 ≤ χ i y := (prof i).1 y
  have low : max (θ y - ε * exp (Y.pos y / 2)) 0 ≤ χ i y + ε * exp (Y.pos y / 2) := (lt_or_ge r |Y.pos y|).elim (fun k => by linarith [out k]) fun k => by
    linarith [under y, mul_le_mul_of_nonneg_left (exp_le_exp.2 (show -r / 2 ≤ Y.pos y / 2 by linarith [neg_le_of_abs_le k])) e.le]
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith [under y, a.1, a.2, le_max_left (θ y - ε * exp (Y.pos y / 2)) 0, max_le (sub_le_self (θ y) w.le) (show 0 ≤ θ y from pos y)]

end FormsAsCovers.Summit.Cover
