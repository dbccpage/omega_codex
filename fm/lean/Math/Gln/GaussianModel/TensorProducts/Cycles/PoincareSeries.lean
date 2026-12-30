import Gln.GaussianModel.TensorProducts.Cycles.Frame
import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Main
import Gln.GaussianModel.TensorProducts.Cycles.Tube.Main
import Gln.GaussianModel.TensorProducts.CuspForms.MildlySmooth

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Theory Real Filter Finset GaussianTensorProducts.Cycle
open GaussianTensorProducts.Window (after)
open scoped Matrix RealInnerProductSpace

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B B' α : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {x x' E E' : ι → P → ℝ}

theorem Theory.Ready.reindex {κ : Type} (h : 𝒯.Ready c B x) (e : κ → ι) : (𝒯.comp e).Ready (c <| e ·) (B <| e ·) (x <| e ·) :=
  ⟨h.isCut.comp e, (h.dirty <| e ·), let ⟨_, s, k⟩ := h.ceiling; ⟨_, s.comp e, (k <| e ·)⟩⟩

theorem Theory.Weighs.reindex {κ : Type} {F} (h : 𝒯.Weighs c B α x E F) (e : κ → ι) :
    (𝒯.comp e).Weighs (c <| e ·) (B <| e ·) (α <| e ·) (x <| e ·) (E <| e ·) (F <| e ·) :=
  ⟨⟨h.bounded.comp e, h.isCut.comp e, h.slim.comp e, (h.eq <| e ·)⟩, ⟨let ⟨_, b, k⟩ := h.weights.out; ⟨_, b.comp e, (k <| e ·)⟩, h.weights.short⟩, (h.height <| e ·)⟩

theorem Theory.Weighs.enlarge {F} (h : 𝒯.Weighs c B α x E F) (k : 𝒯.Ends c B' α x' E') (le : ∀ i, B i ≤ B' i) (v : 𝒯.Vertical fun i p => x i p - x' i p) :
    𝒯.Weighs c B' α x' E' F ∧ ∀ j : ℕ, 𝒯.Null fun i =>
      dv (x i) ^ j * test n (fun p => weight (F i) (c i p)) (x i) (E i) - dv (x' i) ^ j * test n (fun p => weight (F i) (c i p)) (x' i) (E' i) := by
  have w : 𝒯.Weighs c B' α x' E' F := ⟨k, h.weights, fun i _ z => let ⟨g, u, γ, s, e⟩ := h.height i z
    ⟨g, u, γ, fun a b => (s a b).imp (·.trans (le i)) (·.trans (le i)), e⟩⟩
  have same {i p} (m : p ∈ 𝒯.good i) (z : weight (F i) (c i p) ≠ 0) : x i p = x' i p ∧ E i p = E' i p := by
    obtain ⟨σ, a, b⟩ := h.mem_tube m z
    simp [h.eq i p m σ a b, k.eq i p m σ a (b.mono (le i))]
  have g := h.isCut.good; have g' := k.isCut.good
  have a := h.label.test_congr w.label g g' v (.of_tame (S := fun _ => .univ) .one (by simp))
    (fun i p m _ => (eq_or_ne (weight (F i) (c i p)) 0).imp (by simp +contextual) fun z => ⟨rfl, same m z⟩) n
  refine ⟨w, fun j => ((a.times fun i => dv (x' i) ^ j).add (Cong.pow ⟨.dv g, .dv g', (((h.label.lives_test g n).mul (.vertical (g.sub g') v)).null
    fun i p m h => h.2 (sub_eq_zero.2 (same m h.1.1).1)).congr fun i => by rw [divisor_sub₂]⟩ j).null).congr fun i => by ring⟩

namespace Cycle

def Aimed (A : ℝ) (W : GL (Fin n) 𝔸 → ℂ) (χ : Test (Fin n) ℝ) : Prop := ∀ h (j : Fin n), W h ≠ 0 → j.1 + 1 = n → finite (h⁻¹.1 j) ∈ lattice (Fin n) 1 ∧
  ∀ ξ, Test.mirror χ ξ ≠ 0 → ∃ s : ℤ, |s| = 1 ∧ 8 * n ^ 2 * A * ‖real ξ - s • real (h⁻¹.1 j)‖ ≤ 1

theorem Aimed.tuned {A η N T W χ} {a : FramedWhittakerWeight n} (h : Aimed A W χ) (f : a.From N T A η W) (pos : 0 < n) (small : 8 * (n + A) * η ≤ 1) :
    ∃ m : ℕ, m ≠ 0 ∧ m ≤ A ∧ Tuned 1 m η n (a.frame⁻¹ • χ) := by
  obtain ⟨j, e⟩ : ∃ j : Fin n, j.1 + 1 = n := ⟨⟨n - 1, by omega⟩, Nat.sub_add_cancel pos⟩
  obtain ⟨g, z, near, row⟩ := f.point
  obtain ⟨int, aim⟩ := h g j z e
  obtain ⟨m, z, le, row⟩ := row j e int
  have η0 := (abs_nonneg _).trans near
  rw [Int.cast_abs] at le
  have A0 := (abs_nonneg _).trans le
  have one : (1 : ℝ) ≤ n := mod_cast pos
  refine ⟨m.natAbs, by simpa, by simpa, fun ξ z => ?_⟩
  obtain ⟨s, unit, close⟩ := aim _ (right_ne_zero_of_mul (Chain.mirror_act_apply _ χ ξ ▸ z))
  refine ⟨s * m, by zify; rw [abs_mul, unit, one_mul], fun l u _ k => ?_⟩
  have unit : |(s : ℝ)| = 1 := mod_cast unit
  have coord (l) : |real ξ l - s * if l = j then (m : ℝ) else 0| ≤ 1 / (8 * n) + η := by
    have x := abs_mulVec_le (A := a.g.1ᵀ) (f.small · l |>.1) (PiLp.norm_apply_le (real (a.frame⁻¹.1ᵀ *ᵥ ξ) - s • real (g⁻¹.1 j)))
    have back : a.g.1ᵀ *ᵥ (real (a.frame⁻¹.1ᵀ *ᵥ ξ)).ofLp = real ξ := by
      rw [real_mulVec]; change a.g.1ᵀ *ᵥ a.g⁻¹.1ᵀ *ᵥ _ = _
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, a.g.inv_mul]; simp
    replace x := x.trans ((le_div_iff₀ (by positivity)).2 (by linarith) : _ ≤ 1 / (8 * (n : ℝ)))
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, back, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_transpose, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul] at x
    exact (abs_sub_le ..).trans (add_le_add x (by rw [← mul_sub, abs_mul, unit, one_mul]; exact row l))
  have x := abs_mulVec_le (A := .of fun _ l => real ξ l - s * if l = j then (m : ℝ) else 0) (k := l) (v := real u) (b := 2) coord fun i =>
    (lt_or_ge i l).elim (k.low i) fun a => by have := k.high i a; have : η ≤ 1 := (by nlinarith); grind only [abs, max_def]
  have y := mul_le_mul le (k.high j (by omega)) (abs_nonneg _) A0
  rw [← one_mul |(m : ℝ)|, ← unit, ← abs_mul, ← abs_mul] at y
  refine lt_of_eq_of_lt (congrArg _ ?_) (((abs_add_le ..).trans (add_le_add x y)).trans_lt ?_)
  · simp only [show l.1 + 1 = n ↔ j = l by omega, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, sum_sub_distrib, PiLp.inner_apply, unit]
    simp [mul_sub, mul_comm]
  rw [show n * ((1 / (8 * n) + η) * 2) = 1 / 4 + 2 * n * η by field_simp; ring]; nlinarith

variable (P) in
theorem series_off (k : I) : ∃ e : ℕ, ∀ {ι : Type} {R H α : ι → ℝ} {N T W}, Series (n := r k) R N T H α W → Bounded R H → (Bounded R fun i => (N i : ℝ)) →
    (∀ i, N i ≠ 0 ∧ 0 ∉ T i) → letI A i := (N i * big (H i)) ^ e
    ∀ᶠ B in wide R, ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) y x E ϑ S j F, 𝒯.Ready (fun _ => chain k) Q y → 𝒯.Weighs (fun _ => chain k) B α x E F →
    (𝒯.Vertical fun i p => y i p - x i p) → 𝒯.Under α ϑ → 𝒯.Centred α ϑ → (∀ i, N i ∈ 𝒯.levels (fun _ => chain k) i) →
    (∀ i, ∀ p ∈ 𝒯.good i, ∀ m : ℕ, m ≠ 0 → m ≤ A i → (j = 1 → ∃ d ∈ T i, ∃ e, m ∣ (2 * N i * d) ^ e) → m ∉ away (chain k p) → p ∈ S i) →
    (j = 1 ∨ j = 0 ∧ ∃ χ : ι → Test (Fin (r k)) ℝ, (∀ k, Bounded R fun i => (χ i).gauge k) ∧ ∀ i, (χ i).level ∣ 1 ∧ Aimed (A i) (W i) (χ i) ∧
      ∀ p ∈ 𝒯.good i, ϑ i p ≤ after (chain k p) (x i p) (χ i)) →
    (∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < ϑ i p → ∀ h, At (chain k p) h →
      ‖F i h - (exp (position h - α i) ^ j : ℝ) * poincare (W i) h‖ ≤ δ i) →
    𝒯.NullOff S fun i => cut (ϑ i) * dv (x i) ^ j * test (r k) (fun p => weight (F i) (chain k p)) (x i) (E i) := by
  obtain ⟨e, waves⟩ := exists_waves (r k)
  obtain ⟨C, two, η₀, pos, narrow⟩ := exists_narrow (r k)
  refine ⟨e, fun {ι R H α N T W} series bH bN z => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ι → ℝ, ∀ i, (N i * big (H i)) ^ e = A i := ⟨_, fun _ => rfl⟩
  have bA := ((bN.mul bH.big).pow e).congr hA
  have one (i) : 1 ≤ A i := hA i ▸ one_le_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast (z i).1.bot_lt) (one_le_big _))
  obtain ⟨K, bK, k1, k2, k3, k4⟩ := (wide_bounded.and <| (wide_ge (.const 100)).and <| (wide_ge (.const η₀⁻¹)).and <|
    (wide_ge (R := R) (K := fun i => big (R i) ^ 2 / tiny (r k)) (by bounded)).and (wide_ge (K := fun i => 8 * (r k + A i)) (by bounded))).exists
  have k0 (i) : 0 < K i := by linarith [k1 i]
  obtain ⟨ρ, ε, s, a, nested, card, source, coeff, waves, approx⟩ := waves (η := fun i => (K i)⁻¹) series bH bN (by simpa) fun i => ⟨(z i).1, (z i).2, inv_pos.2 (k0 i)⟩
  simp only [hA] at source ⊢
  replace source (t : Σ i, s i) := source t.1 t.2 t.2.2
  have near (t : Σ i, s i) : |position (a t.1 t.2).frame - α t.1| ≤ 26 / 100 := by
    obtain ⟨h, z, l, -⟩ := (source t).point
    linarith [series.short z, inv_anti₀ (by simp) (k1 t.1), abs_sub_le (position (a t.1 t.2).frame) (position h) (α t.1), abs_sub_comm (position h) (position (a t.1 t.2).frame)]
  have freq (l) (t : Σ i, s i) : (a t.1 t.2).m l ≠ 0 := let ⟨_, m, _, d⟩ := ((source t).modulusLeAndDvd l).2
    ne_zero_of_dvd_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (z _).1) (ne_of_mem_of_not_mem m (z _).2))) d
  filter_upwards [wide_bounded, wide_ge (R := R) (K := fun i => r k * (A i * C)) (by bounded), wide_ge (.const 0)] with B bB le B0
  filter_upwards [(tendsto_wide Sigma.fst).eventually <| exists_label (P := P) (k := k) (a := fun t : Σ i, s i => a t.1 t.2) (η := fun t => (K t.1)⁻¹)
    (fun t => ⟨(source t).small, one t.1, le t.1, B0 t.1, near t⟩) (bA.comp _) (bB.comp _) (by simpa using ((Bounded.const 2).mul bN).comp Sigma.fst) waves
    ⟨nested.1.comp _, fun _ => nested.2 _, fun _ _ => nested.3 .., fun j => (nested.4 j).comp _, fun _ _ => nested.5 _ _, fun _ => nested.6 _⟩
    (fun t => (inv_mul_le_iff₀ (k0 _)).2 ((div_le_iff₀ (tiny_pos _)).1 (k3 _))) (fun t => narrow.mono (inv_le_of_inv_le₀ pos (k2 _))) freq]
    with Q main 𝒯 y x E ϑ S j F ready weighs vert under centred level bad kind ⟨δ₁, d1, close⟩
  have sharp := ready.isCut.sharp
  obtain ⟨v, label, off, δ, d, value⟩ := main (𝒯.terms s) _ _ _ _ (S ·.1) j (ready.reindex _) (weighs.reindex _).ends (vert.comp _)
    ⟨under.slim.comp _, (under.le ·.1)⟩ (centred ·.1)
    (fun t => level_mul sharp (level_two sharp) (level t.1)) (fun l t p m => bad _ p m _ (freq l t) ((source t).modulusLeAndDvd l).1 fun _ => ((source t).modulusLeAndDvd l).2) <|
    kind.imp_right fun ⟨e, χ, b, h⟩ => ⟨e, (χ ·.1), fun k => (b k).comp _, fun t =>
      ((h t.1).2.1.tuned (source t) (by have := two_le P k; omega) (mul_inv_le_one_of_le₀ (k4 _) (k0 _).le)).imp fun m ⟨z, l, tuned⟩ =>
        ⟨(h t.1).1, z, tuned, fun p g => ⟨bad _ p g m z l (by omega), fun _ => ((h t.1).2.2 p g).trans (le_abs_self _)⟩⟩⟩
  obtain ⟨δ₂, d2, approx⟩ := approx B bB
  let b (i t) : ℂ := (a i t).coeff * (exp (position (a i t).frame - α i) ^ j : ℝ)
  have bb : Bounded (fun t : Σ i, s i => R t.1) fun t => b t.1 t.2 := coeff.mul ((Bounded.of_le_const (exp 1) fun t => by
    simpa using (le_of_abs_le (near t)).trans (by norm_num : _ ≤ (1 : ℝ))).pow j).ofReal
  obtain ⟨δ₃, d3, pos3, small⟩ := (bb.norm.mul_negligible d).exists_uniform Sigma.fst
  have slim := weighs.slim.min (under.slim.const_mul (.const 2) fun _ => zero_le_two)
  classical
  let w (i t p) : ℂ := if h : t ∈ s i then b i t * v ⟨i, t, h⟩ p else 0
  have ew (t : Σ i, s i) : w t.1 t.2 = fun p => b t.1 t.2 * v t p := by simp [w]
  have g := weighs.isCut.good
  have sum := NullOff.sum_finset (𝒯 := 𝒯) (S := S) (X := fun i t => cut (ϑ i) * dv (x i) ^ j * test (r k) (w i t) (x i) fun p => min (E i p) (2 * ϑ i p)) card <|
    (off.smul bb).congr fun t => by simp only [ew, test_const_mul, mul_smul_comm]
  have label' := weighs.label.of_le slim fun _ _ _ => min_le_left ..
  have trunc := weighs.label.test_trunc label' g under.slim (fun i p m => by have := under.slim.nonneg i p m; grind only [min_def]) (r k)
  refine (sum.add ((trunc.add (label'.test_near (Label.sum_finset (w := w) slim card ?_) g g (by simpa using .zero) (.cut under.slim)
    (δ := fun i => |δ₁ i| + exp 1 ^ j * |δ₂ i| + #(s i) * δ₃ i) (by bounded) (fun i p m z => .inr ⟨?_, rfl, rfl⟩) (r k))).times fun i => dv (x i) ^ j).off).congr
      fun i => by rw [test_sum, ← mul_sum]; ring
  · simpa only [ew] using (Label.const label.isTest.slim bb).mul label
  by_cases tube : p ∈ tube (chain k) (B i) (α i)
  swap
  · have := pos3 i
    rw [not_imp_comm.1 (weighs.mem_tube m) tube, sum_eq_zero fun t h => by simp [w, h, not_imp_comm.1 (value ⟨i, t, h⟩ p m).1 tube], sub_self, norm_zero]
    positivity
  obtain ⟨σ, near, reach⟩ := tube
  obtain ⟨q, pos⟩ := sharp.pos i p m
  obtain ⟨g, sm, stays, e⟩ := id reach
  obtain ⟨u, at'⟩ := exists_at pos stays
  obtain rfl : position (Chain.join g u) = σ := by simpa only [Tube.position_join] using e
  obtain ⟨_, -, out⟩ := weighs.weights.out
  obtain ⟨M, level, -, out⟩ := out i
  rw [weight_eq pos (fun z => (weighs.weights.short z).trans (by norm_num)) reach.dwell_pos.ne' near, at'.valueAt_eq pos out.right out.level ⟨level.1, level.2 p m⟩]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((exp (position (Chain.join g u) - α i) ^ j : ℝ) * ∑ t ∈ s i, (a i t).eval (Chain.join g u)) _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ((close i p m z _ at').trans (le_abs_self _)) ?_)) ?_)
  · rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity)]
    gcongr; exacts [by linarith [le_of_abs_le near], (approx i g u sm near).trans (le_abs_self _)]
  rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ fun t h => le_trans ?_ ((le_abs_self _).trans (small ⟨i, t, h⟩))
  grw [← (value ⟨i, t, h⟩ p m).2 _ z at' reach near, ← norm_mul, norm_sub_rev]
  refine (congrArg _ ?_).le
  rw [← sub_add_sub_cancel (position (Chain.join g u)) (position (a i t).frame) (α i), exp_add]
  simp only [w, h, ↓reduceDIte, b, FramedWhittakerWeight.eval, mul_pow, Complex.ofReal_mul]; ring

end Cycle

theorem Expands.kills {k : I} {F : ι → GL (Fin (r k)) 𝔸 → ℂ} {T K} (e : Expands R T α K F) (b : Bounded R B) :
    ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) y x E ϑ, 𝒯.Ready (fun _ => chain k) Q y →
    𝒯.Weighs (fun _ => chain k) B α x E F → (𝒯.Vertical fun i p => y i p - x i p) → 𝒯.Under α ϑ → 𝒯.Centred α ϑ →
    (∀ i, T i ⊆ 𝒯.levels (fun _ => chain k) i) →
    𝒯.Null fun i => cut (ϑ i) * (dv (x i) * test (r k) (fun p => weight (F i) (chain k p)) (x i) (E i)) := by
  by_cases zero : ∀ i, 0 ∉ T i
  swap; · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ l => (zero fun i m => (l i m).1 rfl).elim
  obtain ⟨W, whit, -, δ, d, close⟩ := e
  obtain ⟨L, bL, level⟩ := whit.level
  choose N mem le level using level
  obtain ⟨H, δ', bH, d', tail⟩ := whit.tail
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by simp, by norm_num⟩
  have series : Series R N T H α fun i h => (exp (-(position h - α i)) : ℝ) * W i h := by
    refine ⟨fun i h u m => ?_, fun i u m h => ?_, ?_, fun z => whit.short (right_ne_zero_of_mul z), _, (Bounded.const (exp 1)).mul_negligible d', fun i h s no => ?_⟩
    · have : position u = 0 := by simp [position, absDet, show Matrix.GeneralLinearGroup.det u = 1 from Units.ext (by simp [Matrix.det_of_isUpperTriangular m.1, m.2])]
      rw [whit.twist i h m, Tube.position_add, this, add_zero, mul_left_comm]
    · simp [level i u m, Tube.position_add, Tube.position_join]
    · convert (mildSmooth_position (R := R) (χ := fun t => (β t * exp (-t) : ℝ)) (Complex.ofRealCLM.contDiff.comp (β.contDiff.mul (by fun_prop)))
        (β.hasCompactSupport.mul_right.comp_left Complex.ofReal_zero) α).mul whit.smooth using 3 with i h
      by_cases z : W i h = 0
      · simp [z]
      rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (whit.short z)), one_mul]
    grw [← tail i h s no, mul_sum]
    refine sum_le_sum fun γ _ => ?_
    by_cases z : W i (h * ratGL γ.out) = 0
    · simp [z]
    rw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le]; gcongr; linarith [neg_le_of_abs_le (whit.short z)]
  obtain ⟨e, main⟩ := series_off P k
  obtain ⟨B', main, b', le⟩ := ((main series bH (bL.of_nonneg (by simp) le) fun i => ⟨ne_of_mem_of_not_mem (mem i) (zero i), zero i⟩).and
    (wide_bounded.and (wide_ge b))).exists
  filter_upwards [main, exists_ends (P := P) (r k) b'] with Q main ends 𝒯 y x E ϑ ready weighs vert under centred sub
  obtain ⟨u, E', slim, ends⟩ := ends 𝒯 _ y α ready
  obtain ⟨big, null⟩ := weighs.enlarge ends le ((slim.vertical.sub vert).congr (by intros; ring))
  have sharp := ready.isCut.sharp
  refine (((main 𝒯 y _ E' ϑ (fun _ => ∅) 1 F ready big (by simpa using slim.vertical) under centred (fun i => sub i (mem i)) (fun i p g m _ _ h no => ?_) (.inl rfl)
    ⟨δ, d, fun i _ _ _ h _ => ?_⟩).null (by simp)).add ((null 1).mul_left (.cut under.slim))).congr fun i => by ring
  · obtain ⟨d, m, e, l⟩ := h rfl
    exact no (((off_of_level sharp (level_mul sharp (level_mul sharp (level_two sharp) (sub i (mem i))) (sub i m)) g).pow e).of_dvd l).away
  simpa only [poincare, Tube.position_rat, tsum_mul_left, pow_one, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add, add_neg_cancel, exp_zero, Complex.ofReal_one,
    one_mul] using close i h

end GaussianTensorProducts
