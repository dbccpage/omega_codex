import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.FullVariance

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory Matrix Mixture Filter Walk
open scoped Matrix.Norms.Elementwise NNReal
universe u v

theorem Walk.exists_mixture {X ι : Type*} [Fintype ι] {s : Set X} (ne : s.Nonempty) (Φ : ι → X → ℝ)
    (h : ∀ w : ι → ℝ, 0 ≤ w → w ≠ 0 → ∃ x ∈ s, ∑ i, w i * Φ i x < 0) :
    ∃ P : Mixture X, (P.eval (fun _ => 1) = 1 ∧ ∀ x ∈ P.support, x ∈ s) ∧ ∀ i, P.eval (Φ i) < 0 := by
  classical
  by_contra n
  let T := {y : ι → ℝ | ∃ P : Mixture X, (P.eval (fun _ => 1) = 1 ∧ ∀ x ∈ P.support, x ∈ s) ∧ ∀ i, P.eval (Φ i) = y i}
  have convex : Convex ℝ T := fun y ⟨P, p, e⟩ z ⟨Q, q, e'⟩ a b ha hb one => ⟨a.toNNReal • P + b.toNNReal • Q, ⟨by simp [p.1, q.1, ha, hb, one],
    fun x m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (fun m => p.2 x (Finsupp.support_smul m)) fun m => q.2 x (Finsupp.support_smul m)⟩,
    by simp [e, e', ha, hb]⟩
  obtain ⟨f, u, A, B⟩ := geometric_hahn_banach_open (s := Set.univ.pi fun _ : ι => Set.Iio (0 : ℝ)) (convex_pi fun _ _ => convex_Iio _)
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio) convex (Set.disjoint_left.2 fun y m ⟨P, p, e⟩ => n ⟨P, p, fun i => e i ▸ m i trivial⟩)
  have A' y (m : y ≤ 0) : f y ≤ u := closure_minimal (t := {y | f y ≤ u}) (fun y m => (A y m).le) (isClosed_le f.continuous continuous_const)
    (by simpa [closure_pi_set])
  obtain ⟨w, e⟩ := exists_dot f
  have B' x (m : x ∈ s) : u ≤ f (Φ · x) := B _ ⟨dirac x, ⟨by simp, by simpa [dirac]⟩, by simp⟩
  simp only [e] at A A' B'
  have pos : 0 ≤ u := by simpa using A' 0 le_rfl
  obtain ⟨x, m, l⟩ := h w (fun i => not_lt.1 fun (l : w i < 0) => by
    have := A' (Pi.single i ((u + 1) / w i)) (Pi.single_nonpos.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) l.le))
    rw [dotProduct_single, mul_div_cancel₀ _ l.ne] at this; linarith) fun z => by simpa [z] using (A (-1) (by simp)).trans_le (B' _ ne.some_mem)
  exact l.not_ge (pos.trans (B' x m))

theorem Walk.exists_filter {X : Type*} {s : Set X} (ne : s.Nonempty) (G : (X → ℝ) → ℝ → Prop)
    (add : ∀ Φ b Φ' b', G Φ b → G Φ' b' → G (fun x => Φ x + Φ' x) (b + b')) (mul : ∀ Φ b, ∀ t > 0, G Φ b → G (t * Φ ·) (t * b))
    (h : ∀ Φ b, G Φ b → ∃ x ∈ s, Φ x < b) : ∃ l : Filter (Mixture X),
      (∃ᶠ P in l, P.eval (fun _ => 1) = 1 ∧ ∀ x ∈ P.support, x ∈ s) ∧ ∀ Φ b, G Φ b → ∀ᶠ P in l, P.eval Φ < b := by
  refine ⟨.generate ((fun y : (X → ℝ) × ℝ => {P | P.eval y.1 < y.2}) '' {y | G y.1 y.2}), frequently_iff.2 fun m => ?_,
    fun Φ b g => mem_generate_of_mem ⟨(Φ, b), g, rfl⟩⟩
  obtain ⟨t, g, f, sub⟩ := Set.exists_subset_image_finite_and.1 (mem_generate_iff.1 m)
  have := f.fintype
  obtain ⟨P, p, q⟩ := exists_mixture ne (fun (y : t) x => y.1.1 x - y.1.2 * 1) fun w p n => by
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := Finset.sum_induction_nonempty (s := {i | w i ≠ 0}) (fun i => w i • i.1) (fun y => G y.1 y.2) (fun _ _ => add _ _ _ _) ⟨i, by simpa⟩
      fun i m => mul _ _ _ ((p i).lt_of_ne' (by simpa using m)) (g i.2)
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul] at this
    simpa [Prod.fst_sum, Prod.snd_sum, mul_sub] using h _ _ this
  simp only [eval_fun_sub, eval_const_mul, p.1] at q
  exact ⟨P, sub (Set.forall_mem_image.2 fun y m => by simpa using q ⟨y, m⟩), p⟩

variable {m : Side → ℝ}

theorem System.exists_filter (hm : ∀ σ, 0 < m σ) {ε : ℝ} (pos : 0 < ε) : ∃ K ≥ 0, ∀ {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Preorder C]
    (Y : System I C m) c (L₀ : Matrix I I ℝ), ∃ l : Filter (Mixture (C × Matrix I (Fin 2) ℝ)),
      (∃ᶠ P in l, P.eval (fun _ => 1) = 1 ∧ ∀ p ∈ P.support, c ≤ p.1 ∧ ∀ i j, ∃ q : ℚ, p.2 i j = (q : ℝ)) ∧
      ∀ Φ b, ((∀ c, Tame fun L => Φ (c, L)) ∧ ∃ a ≥ 0, ∃ φ ψ χ, Spreads φ ψ ∧ Spreads ψ χ ∧
        a * (ε * (Y.pull L₀).size + K * (Y.pull L₀).standardSecondMomentWithError c) + ∫ s, χ (L₀ *ᵥ s) ∂std I < b ∧
        ∀ c n (L : Matrix I (Fin n) ℝ), ∫ x, Φ (c, L * frame x) ∂std (Fin n × Fin 2) ≤ a * (Y.pull L).varianceDefect c + ∫ u, φ (L *ᵥ u) ∂std _) →
          ∀ᶠ P in l, P.eval Φ < b := by
  obtain ⟨K, k, H⟩ := exists_varianceDefect_le.{u, v} hm pos
  refine ⟨K, k, fun {I C} _ _ _ Y c L₀ => Walk.exists_filter (s := {p : C × Matrix I (Fin 2) ℝ | c ≤ p.1 ∧ ∀ i j, ∃ q : ℚ, p.2 i j = q})
    ⟨(c, 0), le_rfl, fun _ _ => ⟨0, by simp⟩⟩ _ ?_ ?_ ?_⟩
  · rintro Φ b Φ' b' ⟨t, a, p, φ, ψ, χ, s, r, l, h⟩ ⟨t', a', p', φ', ψ', χ', s', r', l', h'⟩
    refine ⟨fun c => (t c).add (t' c), a + a', by positivity, _, _, _, s.add s', r.add r', ?_, fun c n L => ?_⟩
    · rw [mean_add (r.comp _).2 (r'.comp _).2]; linarith
    rw [mean_add ((t c).comp (.matMul (.const L) Tame.id.frame)) ((t' c).comp (.matMul (.const L) Tame.id.frame)), mean_add (s.comp _).1 (s'.comp _).1]
    linarith [h c n L, h' c n L]
  · rintro Φ b w q ⟨t, a, p, φ, ψ, χ, s, r, l, h⟩
    refine ⟨fun c => .mul (.const _) (t c), w * a, by positivity, _, _, _, s.mul q.le, r.mul q.le, ?_, fun c n L => ?_⟩ <;> simp only [integral_const_mul]
    exacts [by linarith [mul_lt_mul_of_pos_left l q], by linear_combination w * h c n L]
  rintro Φ b ⟨t, a, p, φ, ψ, χ, s, r, l, h⟩
  obtain ⟨a', lt, l⟩ := ((((continuous_mul_const _).add_const _).tendsto a).eventually_lt_const l).exists_gt
  have q := p.le.trans_lt lt
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (sub_pos.2 l) a'
  obtain ⟨n, L, c', le, H⟩ := H (Y.pull L₀) c ((s.comp L₀).mul (inv_pos.2 q).le) ((r.comp L₀).mul (inv_pos.2 q).le) η hη
  obtain ⟨x, mean⟩ := exists_le_integral (((t c').comp (.matMul (.const (L₀ * L)) Tame.id.frame)).integrable (μ := std _))
  replace H := mul_le_mul_of_nonneg_left H q.le
  simp only [integral_const_mul, mul_add, mul_inv_cancel_left₀ q.ne', pull_pull, mulVec_mulVec] at H
  have := ((Y.pull (L₀ * L)).instabilityBound_nonneg c').trans (instabilityBound_le_totalDefect ..)
  have good : Φ (c', L₀ * L * frame x) < b := by linear_combination mean + h c' n (L₀ * L) + H + small + (Y.pull (L₀ * L)).varianceDefect c' * lt.le
  obtain ⟨Q, good⟩ := (DenseRange.piMap fun _ : I => DenseRange.piMap fun _ : Fin 2 => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (isOpen_lt (t c').1 (continuous_const (y := b))) ⟨_, good⟩
  exact ⟨(c', _), ⟨le, fun i j => ⟨Q i j, rfl⟩⟩, good⟩

end GaussianFoundations.Points.Construction.Plane
