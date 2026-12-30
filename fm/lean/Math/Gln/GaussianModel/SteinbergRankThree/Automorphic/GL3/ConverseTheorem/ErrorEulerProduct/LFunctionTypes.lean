import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.WeakFunctionalEquation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic

noncomputable section
namespace AutomorphicGLn.Converse.Error
open AutomorphicGLn.Statement Complex ComplexConjugate Filter MeasureTheory AutomorphicGLn.Input.Continuation

variable {k : Type} [Field k] [NumberField k] {η : ℝ} {F : Forms k}

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem isGood_of_hol {a : Power k → ℂ} {L : ℂ → ℂ} {δ A c c' f C D : ℝ} {bad : Finset ℕ} (h : HolomorphicContinuationBound a δ A c f C L)
    (h' : TwistFunctionalEquation δ c bad L) (hδ : η ≤ δ) (hη : η ≤ 1 / 6) (hA : 0 ≤ A) (hD : 0 ≤ D) (hc : c ≤ c') (pos : 0 < c')
    (ha : ∀ n, ‖a n‖ ≤ c') (f₀ : 0 ≤ f) (hf : f ≤ Real.exp (2 * D)) (C₁ : 1 ≤ C) (hC : C ≤ Real.exp (D / c')) :
    IsGood η ((2 * A + 1) * D) c' (clear bad) a L where
  coeff n := (ha n).trans (le_mul_of_one_le_right pos.le (Real.one_le_exp (mul_nonneg (by linarith) (deg_pos n).le)))
  eq s hs := (h.eq s (by linarith)).trans (euler_eq _ _)
  analytic := h.analytic.mono fun _ hs => (sub_le_sub_left hδ _).trans hs
  bound s hs := by
    have : C + ‖s‖ ≤ Real.exp (D / c' + ‖s‖) := by
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp ‖s‖, Real.one_le_exp (show 0 ≤ D / c' by positivity), norm_nonneg s]
    calc ‖L s‖ ≤ c * f ^ A * (C + ‖s‖) ^ c := h.bound s (by linarith)
      _ ≤ Real.exp c' * Real.exp (2 * D) ^ A * (C + ‖s‖) ^ c' := by
        gcongr
        exacts [hc.trans (le_exp_self _), by linarith [norm_nonneg s]]
      _ ≤ Real.exp c' * Real.exp (2 * D) ^ A * Real.exp (D / c' + ‖s‖) ^ c' := by gcongr
      _ = _ := by simp only [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp; ring
  symm s hs := h'.symm s (hs.trans_le hδ)
  transform φ t u := by
    obtain ⟨i, b⟩ := h'.transform φ t.smooth t.compact fun _ hx => u hx
    refine ⟨(∫ t : ℝ, phase L t * hat φ t) / (2 * Real.pi), ?_, le_trans ?_ (b.trans (by gcongr))⟩
    · simp only [Pairs, add_conj]
      exact ⟨i, (mul_div_cancel₀ _ (by simp)).symm⟩
    · simp [hat, abs_of_pos Real.pi_pos]

theorem sum_pow_tensor (s t : Multiset ℂ) (j : ℕ) :
    ((tensor s t).map (· ^ j)).sum = (s.map (· ^ j)).sum * (t.map (· ^ j)).sum := by
  induction s using Multiset.induction with
  | empty => simp [tensor]
  | cons a s ih => simp_all [tensor, mul_pow, Multiset.sum_map_mul_left, add_mul]

variable (F η) in
def TwistsWell (M : Power k → ℂ) (r N : ℕ) : Prop :=
  ∃ c, ∀ π, F.IsRegular π → F.rank π = N → ∀ H, F.conductor π ≤ Real.exp H →
    ∃ a L, IsGood η (r * H) c (Set.Ioi (1 / 2)) a L ∧ ∀ n : Power k, ¬n.1.asIdeal ∣ F.cond π → a n = M n * F.seq π n

theorem twistsWell_seq (P : F.ImaginaryQuadraticCuspFormHypotheses) (hη : 0 < η) (σ : F.Form) {r N : ℕ} (hr : F.rank σ ≤ r) (hN : r < N)
    (small : 3 * η ≤ 1 / (r ^ 2 + 1)) (half : η ≤ 1 / 2) : TwistsWell η F (F.seq σ) (F.rank σ) N := by
  obtain ⟨τ, y, nτ, rτ, sτ, -⟩ := P.exists_normalised σ
  obtain ⟨c₀, hc₀⟩ := P.convexity (F.rank σ) N
  obtain ⟨c, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (6 * (F.rank σ * N) : ℝ)).and
    ((eventually_ge_atTop (c₀ * F.conductor τ ^ N + 2 * F.rank σ * N * |y|)).and (eventually_ge_atTop 0))).exists
  refine ⟨c, fun π reg rπ H hH => ?_⟩
  obtain ⟨π', reg', r', c', a', α', -⟩ := P.exists_dual reg
  rw [rπ] at r'
  have ne : τ ≠ π' := fun e => by subst e; omega
  obtain ⟨β, R⟩ := P.rankinSelberg τ π' nτ reg'.isNormalised
  have θ : P.θ τ + P.θ π' ≤ 1 / 2 - 3 * η := by linarith [P.tempered π' reg', P.θ_le_of_rank (rτ.trans_le hr)]
  obtain ⟨μ, f, Λ, ⟨hf, eq, mer, ε, symm⟩, card, hμ⟩ := R.equation
  have hL : Differentiable ℂ (P.L τ π') := fun s => (R.analytic s (.inl ne)).differentiableAt
  obtain ⟨sy, tr⟩ := weak_equation hη hf (μ := μ) (fun m hm => by linarith [hμ m hm]) hL mer
    (fun s hs => by rw [eq s hs, R.eq s (by linarith), outer]) symm y (R.eq (2 + y * I) (by simp) ▸ exp_ne_zero _)
  refine ⟨shift (powerSums β) (y * I), fun s => P.L τ π' (s + y * I),
    ⟨fun n => ?_, fun s hs => ?_, fun s _ => Differentiable.analyticAt (by fun_prop) s, fun s hs => ?_, sy, fun φ t u => ?_⟩,
    fun n hn => ?_⟩
  · rw [norm_shift, show (y * I).re = 0 by simp, neg_zero, zero_mul, Real.exp_zero, mul_one]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (Real.exp ((1 / 2 - 3 * η) * deg n)) ?_).trans ?_)
    · simp only [Multiset.forall_mem_map_iff, norm_pow]
      intro z hz
      grw [(R.bound n.1 z hz).trans (Real.rpow_le_rpow_of_exponent_le (mod_cast one_le_two.trans (two_le_placeNorm₃ _)) θ),
        ← size_rpow, size, Nat.cast_pow, Real.rpow_pow_comm (placeNorm_pos₈ _).le]
    · simp only [Multiset.card_map, R.card, rτ, r', nsmul_eq_mul, Nat.cast_mul]
      gcongr; linarith
  · rw [R.eq _ (by simp; linarith), euler_eq]
    congr 2; ext n
    simp only [term, shift, neg_add, add_mul, exp_add]; ring
  · have b := hc₀ τ π' nτ reg'.isNormalised rτ r' (s + y * I) (by simp; linarith)
    simp only [ne, ↓reduceIte, one_mul] at b
    have := P.four_le_conductor π'
    have x : F.conductor π' ≤ Real.exp H := by rwa [Forms.conductor, c', a']
    have z : 1 + ‖s + y * I‖ ≤ Real.exp (‖s‖ + |y|) := by
      have : ‖s + y * I‖ ≤ ‖s‖ + |y| := norm_add_le_of_le le_rfl (by simp)
      linarith [Real.add_one_le_exp (‖s‖ + |y|)]
    grw [b, le_exp_self (c₀ * _), x, z, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    push_cast
    nlinarith [norm_nonneg s]
  · obtain ⟨r, p, b⟩ := tr φ t u
    refine ⟨r, p, b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    rw [card, rτ, r']; push_cast; linarith
  · rw [sτ]
    simp only [shift, Forms.seq, powerSums, R.unramified n.1 (c' ▸ hn), sum_pow_tensor, α', Multiset.map_map,
      Function.comp_def, conj_conj]
    ring

theorem twistsWell_sum [IsImaginaryQuadratic k] (P : F.ImaginaryQuadraticCuspFormHypotheses) (hη : 0 < η) (l : Multiset F.Form) {r N : ℕ}
    (hr : ∀ σ ∈ l, F.rank σ ≤ r) (hN : r < N) (small : 3 * η ≤ 1 / (r ^ 2 + 1)) (half : η ≤ 1 / 2) :
    TwistsWell η F (fun n => (l.map (F.seq · n)).sum) (l.map F.rank).sum N := by
  induction l using Multiset.induction with
  | empty => exact ⟨0, fun _ _ _ _ _ => ⟨0, 1, by simpa using isGood_one, by simp⟩⟩
  | cons σ l ih =>
    rw [Multiset.forall_mem_cons] at hr
    obtain ⟨c, h⟩ := twistsWell_seq P hη σ hr.1 hN small half
    obtain ⟨c', h'⟩ := ih hr.2
    refine ⟨c + c', fun π x y H z => ?_⟩
    obtain ⟨a, L, g, e⟩ := h π x y H z
    obtain ⟨a', L', g', e'⟩ := h' π x y H z
    exact ⟨_, _, (g.mul hη g').mono (by simp [add_mul]) subset_rfl, fun n hn => by simp [e n hn, e' n hn, add_mul]⟩

end AutomorphicGLn.Converse.Error
