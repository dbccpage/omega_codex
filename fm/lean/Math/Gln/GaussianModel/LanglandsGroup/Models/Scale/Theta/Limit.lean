import Gln.GaussianModel.Foundations.Theta.ThetaCode
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Separation

noncomputable section
open GaussianFoundations GaussianFoundations.Theta
namespace LanglandsGroupTheory.AnyScale
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped BigOperators Nat
variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] [Reductions L] {C ε : ℝ}

variable {c : ℕ → ℝ}

variable {𝓜 : LargeMatrices K L} [Lines 𝓜] (T : Test 𝓜) (B : Bubbles 𝓜 C)

def Test.Steady (c : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧
  Fast c fun m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V → ∀ D, meanDist D (T.val m x') (T.val m x) ≤ ε

theorem Test.steady : ∀ᶠ c in atTop, T.Steady c := by
  choose V v u H using fun i : ℕ => T.exists_near (Nat.one_div_pos_of_nat (n := i))
  refine (eventually_fast (Q := fun i m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V i → ∀ D,
    meanDist D (T.val m x') (T.val m x) ≤ 2 * (1 / (i + 1))) fun i => ⟨1, one_pos, ?_⟩).mono fun c h ε e => ?_
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (Nat.one_div_pos_of_nat (n := i))] with m l _
    exact (tendsto_inorm.eventually_le_const one_pos).and ((H i).mono fun x H x' v D => meanDist_le fun z k => by linarith [(H x' v z k).1 m])
  obtain ⟨i, l⟩ := exists_nat_one_div_lt (half_pos e)
  exact ⟨V i, v i, u i, fun x r t => (h i x r t).mono fun n h => ⟨h.1, fun x' v D => by linarith [h.2 x' v D]⟩⟩

include B in
theorem Test.exists_stages (p : ∀ n, 0 < c n) (S : T.Steady c) : ∃ X : ℕ → Ideles.Class K → L.Sub Unit,
    (∀ z, ∀ᶠ n in atTop, Bdl (X n z) ∧ ht (X n z) / c n ≤ (C * radiusSize K + 2) * Real.exp (pos z)) ∧
    ∀ x x' : Idele K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ V,
      |dist (red V (X n x)) (red V (X n x')) - meanDist V (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))| ≤ ε := by
  obtain ⟨r, fin, t⟩ := exists_nets K
  have low (n : ℕ) (x) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧ (inorm x ≤ 1 →
      (∀ z, dist (f z) (T.val n ! x z) ≤ C / n !) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * (n ! / inorm x)) := by
    by_cases l : inorm x ≤ 1
    · simpa [l] using T.exists_low B n.factorial_pos l
    · exact ⟨_, T.isTest.isStep.comp fun _ => ⊥, by simp [l]⟩
  choose f s b low using low
  choose A h d using fun n => have := (fin n).to_subtype
    exists_mix (fun x : Set.range (r n) => s n (x * shift K c n)) (fun _ => b _ _) (ε := min 1 (c n) * (1 / (n + 1))) (by have := p n; positivity)
  have tiny := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have norm z : Tendsto (fun n => inorm (r n z)) atTop (𝓝 (Real.exp (-pos z))) := by
    simpa only [inorm_eq_exp] using! ((continuous_pos.tendsto z).comp (t z)).neg.rexp
  have le z := ((S 1 one_pos).choose_spec.2.2 _ _ (norm z)).mono fun _ => And.left
  refine ⟨fun n z => A n ⟨_, z, rfl⟩, fun z => ?_, fun x x' ε e => ?_⟩
  · filter_upwards [le z, ((((norm z).inv₀ (Real.exp_ne_zero _)).const_mul (C * radiusSize K + 1)).add tiny).eventually_le_const
      (u := (C * radiusSize K + 2) * Real.exp (pos z)) (by simp [Real.exp_neg, Real.exp_pos])] with n l u
    have := p n
    refine ⟨(h ..).1, le_trans ?_ u⟩
    grw [(h ..).2, (low n _ l).2, min_le_right, map_mul, inorm_shift this]; apply le_of_eq; field
  have near (x : Idele K) : ∀ᶠ n in atTop, ∀ V, meanDist V (f n (r n x * shift K c n)) (T.val n ! (x * shift K c n)) ≤ 2 * (ε / 5) := by
    obtain ⟨V, v, -, F⟩ := S (ε / 5) (by positivity)
    filter_upwards [le x, F.const x, (tendsto_div_nhds_one_iff.2 (t x)).eventually_mem v, factorial_tendsto_atTop.eventually
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < ε / 5))] with n l F v k D
    grw [meanDist_triangle (s ..) (T.isStep_val n ! (r n x * shift K c n)) (T.isStep_val ..), meanDist_le fun z _ => (low n _ l).1 z,
      F.2 _ (by rwa [mul_div_mul_right_eq_div]), k, two_mul]
  filter_upwards [near x, near x', tiny.eventually_le_const (by positivity : 0 < ε / 5)] with n a a' l V
  refine ((abs_sub_le _ _ _).trans (add_le_add (d ..) (abs_meanDist_sub (s ..) (s ..) (T.isStep_val ..) (T.isStep_val ..)))).trans ?_
  grw [min_le_left]; linarith [a V, a' V]

include B in
theorem exists_theta [PrimeFacts K] [MarksSeparate 𝓜] {u : Ideles.Class K} (u0 : pos u = 0) (ne : u ≠ 1) : ∃ O ∈ 𝓝 u, ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L' (Spot K)),
      (∀ n p, Λ.term n (D.div p) = c n • 𝓜.div p) → ∃ N A, IsTheta D N A ∧ ∀ v ∈ O, A v ≠ A 1 := by
  induction u using QuotientGroup.induction_on with | H u
  obtain ⟨T, a, a0, apart⟩ := exists_apart B (u := u) (by simp [inorm_eq_exp, u0]) ne
  obtain ⟨C', cong⟩ := T.congruent B
  choose P big cong using fun g : ℕ => cong (g + 1) g.succ_pos
  obtain ⟨O, o, -, near⟩ := T.exists_near (ε := a / 3) (by positivity)
  refine ⟨{v | v / u ∈ O}, (continuous_div_right' _).tendsto' _ _ (div_self' _) o, ?_⟩
  have F₁ := eventually_fast fun g => ⟨g + 1, g.succ_pos, (eventually_gt_atTop 0).mono (cong g)⟩
  have F₂ := eventually_fast (Q := fun _ m x => ∀ v : Idele K, ↑(v / u) ∈ O → a / 3 ≤ meanDist 0 (T.val m (v * x)) (T.val m x)) fun _ => by
    refine apart.imp fun g => .imp_right fun h => ?_
    filter_upwards [h, (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (by positivity : 0 < a / 3)] with m h l d
    have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_inorm.const_mul (inorm u))
    filter_upwards [h d, t.eventually near] with x h near v o
    have := meanDist_le (V := 0) fun z k => (near (v * x) (by rwa [mul_div_mul_right_eq_div]) z k).1 m
    rw [meanDist_comm] at this
    linarith [meanDist_triangle (V := 0) (T.isStep_val m (u * x)) (T.isStep_val m (v * x)) (T.isStep_val m x)]
  filter_upwards [T.steady, F₁, F₂] with c S F₁ F₂ 𝒰 L' _ Λ D term
  obtain ⟨X, h, d⟩ := T.exists_stages B Λ.pos S
  choose A lim using fun z => Λ.exists_lim (.of_ht_le (Λ.le_atTop (h z)))
  replace h z := (lim z).ht_le (Λ.le_atTop (h z))
  have mean {x x' : Idele K} (V : ℕ → L.Div) {r} (t : Tendsto (fun n => dist (red (V n) (X n x)) (red (V n) (X n x'))) 𝒰 (𝓝 r)) :
      Tendsto (fun n => meanDist (V n) (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))) 𝒰 (𝓝 r) :=
    t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => Λ.le_atTop ((d x x' ε e).mono fun n h => by simpa using! h (V n)))
  have mean₀ (x x' : Idele K) := mean (x := x) (x' := x') (r := dist (A x) (A x')) (fun _ => 0) (by simpa using (lim x).tendsto_dist (lim x'))
  have unif (ε) (e : 0 < ε) : ∃ V ∈ 𝓝 1, ↑(U K T.N) ⊆ V ∧ ∀ v ∈ V, ∀ z, dist (A (z * v)) (A z) ≤ ε := by
    obtain ⟨V, n, s, F⟩ := S ε e
    refine ⟨V, n, s, QuotientGroup.forall_mk.2 fun v m => QuotientGroup.forall_mk.2 fun x => le_of_tendsto (mean₀ (x * v) x) ?_⟩
    exact Λ.le_atTop ((F.const x).mono fun n h => h.2 _ (by rwa [mul_div_mul_right_eq_div, mul_div_cancel_left]) 0)
  refine ⟨T.N, A, ⟨T.isTest.ne_zero, fun v m z => eq_of_forall_dist_le fun ε e => ?_, fun ε e => ?_, fun z => (h z).1, ⟨_, fun z => (h z).2⟩,
    C', fun h h0 => ?_⟩, QuotientGroup.forall_mk.2 fun v o => dist_pos.1 ?_⟩
  · obtain ⟨V, -, s, H⟩ := unif ε e; exact H v (s m) z
  · obtain ⟨V, n, -, H⟩ := unif ε e; exact mem_of_superset n H
  · obtain ⟨g, l⟩ := exists_nat_one_div_lt h0
    refine mem_of_superset (big g) fun p m => QuotientGroup.forall_mk.2 fun x j => ?_
    have lp := log_pnorm_pos p
    have x0 := inorm_pos x
    refine le_of_tendsto (mean (x := x * primeIdele p ^ j) (x' := x) (fun n => (h * n ! / inorm (x * shift K c n) * Real.log (pnorm p)) • 𝓜.div (some p))
      (((lim _).tendsto_distAt (lim _) (by rw [map_smul, D.divisorDegree_div]; positivity)).congr fun n => ?_)) (Λ.le_atTop (((F₁ g).const x).mono fun n H => ?_))
    · have := inorm_pos (x * shift K c n)
      rw [← distAt_eq (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)), map_smul, term, smul_smul]
      congr 2
      rw [map_mul, inorm_shift (Λ.pos n), inorm_eq_exp, Real.exp_neg]; field
    · rw [mul_right_comm x]; exact H p m j h (by simpa using l.le)
  · exact (by positivity : 0 < a / 3).trans_le (ge_of_tendsto (mean₀ v 1) (Λ.le_atTop (((F₂ 0).const 1).mono fun n H => by simpa using H v o)))

end LanglandsGroupTheory.AnyScale
