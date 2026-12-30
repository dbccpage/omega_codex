import Gln.GaussianModel.RankTwo.Planes.Matrices.AdmissibleNumbers

namespace RankTwoForms.Planes.Siegel
open GaussianFoundations Maass Filter Matrix Topology NumberField IsDedekindDomain Module
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
variable {τ : Scale} {ι ι' ι'' : τ → Type} {K : Type} [Field K] [NumberField K]

theorem exists_rows {k m n : Type} [Field k] [Fintype m] [Fintype n] (a : Matrix m n k) :
    ∃ f : Fin a.rank → m, LinearIndependent k (a.submatrix f id).row ∧ ∀ x, a.submatrix f id *ᵥ x = 0 → a *ᵥ x = 0 := by
  obtain ⟨g, mem, span, li⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range a.row)
  choose f e using mem
  obtain rfl := funext e
  rw [rank_eq_finrank_span_row]
  refine ⟨f, li, fun x z => funext fun u => ?_⟩
  exact Submodule.span_induction (p := fun r _ => r ⬝ᵥ x = 0) (Set.forall_mem_range.2 (congrFun z)) (by simp) (by simp +contextual) (by simp +contextual)
    (span.ge (Submodule.subset_span ⟨u, rfl⟩))

variable (K) in
theorem exists_small : ∀ᶠ A : ℝ in atTop, ∀ {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (m : ℕ), card β ≤ A → (∀ k l, house (a k l : K) ≤ A) →
    (m + 1) * card α < m * card β → ∃ x ≠ 0, a *ᵥ x = 0 ∧ ∀ l, house (x l : K) ≤ A ^ (3 * m + 1) := by
  classical
  obtain ⟨c, h⟩ : ∃ c : ℝ, ∀ {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → 0 < card α → card α < card β →
      (∀ k l, house (a k l : K) ≤ A) → ∃ x, x ≠ 0 ∧ a *ᵥ x = 0 ∧ ∀ l, house (x l : K) ≤ c * (c * card β * A) ^ ((card α : ℝ) / (card β - card α)) :=
    ⟨_, fun a _ n p l h => house.exists_ne_zero_int_vec_house_le K a n p l rfl h rfl⟩
  filter_upwards [eventually_ge_atTop |c|, eventually_ge_atTop 1] with A big one α β _ _ a m q b l
  have lt : card α < card β := by contrapose! l; gcongr; omega
  obtain rfl | n := eq_or_ne a 0
  · have := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt lt)
    exact ⟨1, one_ne_zero, by simp, fun _ => by simpa [house] using one_le_pow₀ one⟩
  refine (h a A n (Fintype.card_pos_iff.2 (Function.ne_iff.1 n).nonempty) lt b).imp fun x h => ⟨h.1, h.2.1, fun k => (h.2.2 k).trans ((le_abs_self _).trans ?_)⟩
  have r : (0 : ℝ) < card β - card α := by simpa
  rw [abs_mul, pow_succ', pow_mul, ← Real.rpow_natCast _ m]
  gcongr
  calc _ ≤ |c * card β * A| ^ ((card α : ℝ) / (card β - card α)) := Real.abs_rpow_le_abs_rpow ..
    _ ≤ (A ^ 3) ^ ((card α : ℝ) / (card β - card α)) := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (show 0 < A by positivity), pow_three']; gcongr
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one) ((div_le_iff₀ r).2 (by rify at l; linarith))

theorem exists_norm {d : 𝓞 K} (n : d ≠ 0) : ∃ (y : 𝓞 K) (z : ℕ), z ≠ 0 ∧ y * d = z ∧ house (y : K) ≤ house (d : K) ^ (finrank ℚ K - 1) := by
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (.span {d}))
  refine ⟨y, _, by simpa, e, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (house_nonneg _) _)).2 fun σ => le_of_mul_le_mul_left ?_ (show 0 < ‖σ d‖ by simpa)
  refine le_of_eq_of_le ?_ (norm_norm_le_norm_mul_house_pow (d : K) σ)
  simpa [← Algebra.coe_norm_int, mul_comm, Int.norm_eq_abs] using congrArg (fun x : 𝓞 K => ‖σ x‖) e

variable (K) in
theorem exists_pivots (m : ℕ) : ∃ r : ℕ, ∀ᶠ A : ℝ in atTop, ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (g : Matrix (α ⊕ γ) β (𝓞 K)), card β ≤ A →
    (∀ k l, house (g k l : K) ≤ A) → (∀ x, g *ᵥ x = 0 → x = 0) → ∃ P : Finset γ, m * card β ≤ (m + 1) * (card α + P.card) ∧ ∀ j ∈ P, ∃ (x : β → 𝓞 K) (z : ℕ),
      (∀ l, house (x l : K) ≤ A ^ r) ∧ (z ≠ 0 ∧ z ≤ A ^ r) ∧ (∀ k, (g *ᵥ x) (.inl k) = 0) ∧ (g *ᵥ x) (.inr j) = z ∧ ∀ k ∈ P, k ≠ j → (g *ᵥ x) (.inr k) = 0 := by
  classical
  use (3 * m + 3) * (finrank ℚ K - 1 + 1)
  filter_upwards [exists_small K, eventually_ge_atTop 1] with A small one α β γ _ _ _ g q b inj
  obtain ⟨P, min⟩ := exists_minimal_of_wellFoundedLT (fun P : Finset γ => ∀ x : β → 𝓞 K, (∀ l, house (x l : K) ≤ A ^ (3 * m + 1)) → (∀ k, (g *ᵥ x) (.inl k) = 0) →
    (∀ k ∈ P, (g *ᵥ x) (.inr k) = 0) → x = 0) ⟨.univ, fun x _ h h' => inj x (funext (Sum.forall.2 ⟨h, by simpa using h'⟩))⟩
  refine ⟨P, not_lt.1 fun l => ?_, fun j mem => ?_⟩
  · obtain ⟨x, n, z, s⟩ := small (g.submatrix (Sum.map id ((↑) : P → γ)) id) m q (fun _ _ => b ..) (by simpa using l)
    exact n (min.1 x s (congrFun z <| .inl ·) fun k m => congrFun z (.inr ⟨k, m⟩))
  have := min.not_prop_of_lt (Finset.erase_ssubset mem)
  push Not at this
  obtain ⟨x, s, z, z', n⟩ := this
  obtain ⟨y, d, pos, e, l⟩ := exists_norm (d := (g *ᵥ x) (.inr j)) fun e => n (min.1 x s z (by grind))
  have val : house ((g *ᵥ x) (.inr j) : K) ≤ A ^ (3 * m + 3) := calc
    _ ≤ ∑ _ : β, A * A ^ (3 * m + 1) := by
      simp only [mulVec, dotProduct, map_sum, map_mul]
      exact (house_sum_le_sum_house ..).trans (Finset.sum_le_sum fun l _ => (house_mul_le ..).trans (mul_le_mul (b ..) (s l) (house_nonneg _) (by positivity)))
    _ ≤ A * (A * A ^ (3 * m + 1)) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; gcongr
    _ = _ := by ring
  have mul (w : 𝓞 K) (h : house (w : K) ≤ A ^ (3 * m + 3)) : house ((y * w : 𝓞 K) : K) ≤ A ^ ((3 * m + 3) * (finrank ℚ K - 1 + 1)) := by
    rw [pow_mul, pow_succ]
    exact (house_mul_le (y : K) w).trans (mul_le_mul (l.trans (pow_le_pow_left₀ (house_nonneg _) val _)) h (house_nonneg _) (by positivity))
  refine ⟨y • x, d, fun l => mul _ ((s l).trans (pow_le_pow_right₀ one (by omega))), ⟨pos, by simpa [e, house] using mul _ val⟩, ?_⟩
  simp +contextual [mulVec_smul, z, z', e]

theorem abs_le_one (𝔭) (x : 𝓞 K) : Spot.abs (some 𝔭) (x : K) ≤ 1 := by
  simpa [Spot.abs, FinitePlace.norm_embedding] using! FinitePlace.norm_le_one K 𝔭 x

theorem exists_integer {x : K} (h : ∀ 𝔭, Spot.abs (some 𝔭) x ≤ 1) : ∃ y : 𝓞 K, y = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun 𝔭 => (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).1 (h 𝔭)

theorem exists_denom (D : Spot K →₀ ℝ) : ∃ d : ℕ, d ≠ 0 ∧ ∀ 𝔭, Spot.abs (some 𝔭) (d : K) ≤ Real.exp (-D (some 𝔭)) := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add D E h h' =>
    obtain ⟨⟨d, n, h⟩, d', n', h'⟩ := And.intro h h'
    exact ⟨_, mul_ne_zero n' n, fun 𝔭 => by simpa using Adic.abs_mul_le_exp (h' 𝔭) (h 𝔭)⟩
  | single v c =>
    obtain _ | 𝔭 := v
    · exact ⟨1, by simp⟩
    obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-c)) ((FinitePlace.norm_lt_one_iff_mem K 𝔭 _).2 𝔭.asIdeal.absNorm_mem)
    refine ⟨𝔭.asIdeal.absNorm ^ n, pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 𝔭.ne_bot), fun 𝔮 => ?_⟩
    obtain rfl | e := eq_or_ne 𝔭 𝔮
    · rw [FinitePlace.norm_embedding] at l; simpa [Spot.abs] using l.le
    · simpa [e] using abs_le_one 𝔮 (𝔭.asIdeal.absNorm ^ n)

theorem _root_.RankTwoForms.Planes.Entries.exists_integers {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (d : ℕ) (C : ℝ), d ≠ 0 ∧ 1 ≤ C ∧
      ∀ᶠ i in τ.𝒰, ∀ u v, ∃ y : 𝓞 K, e y = d ^ τ.N i * a i u v ∧ house (y : K) ≤ Real.exp (C * τ.N i) := by
  obtain ⟨K, _, _, e, b, ⟨D, h⟩, eq⟩ := h.exists_admissible
  obtain ⟨d, n, l⟩ := exists_denom D
  obtain ⟨E, -, k⟩ := Adic.exists_abs_le (d : K)
  refine ⟨K, _, ‹_›, e, d, max 1 (E none + D none), n, le_max_left .., ?_⟩
  filter_upwards [h, eq] with i h eq u v
  obtain ⟨y, hy⟩ := exists_integer (x := d ^ τ.N i * b i u v) fun 𝔭 => (Adic.abs_mul_le_exp (r := τ.N i * -D (some 𝔭))
    (by rw [Real.exp_nat_mul, Spot.abs, map_pow]; gcongr; exact l 𝔭) (h ..)).trans (by simp [mul_comm])
  refine ⟨y, by simp [hy, eq], le_of_pow_le_pow_left₀ (finrank_pos (R := ℚ) (M := K)).ne' (by positivity) (.trans ?_ (le_self_pow₀ (Real.one_le_exp (by positivity)) finrank_pos.ne'))⟩
  rw [hy]
  refine (Adic.abs_mul_le_exp (v := none) (r := τ.N i * E none) ?_ (h ..)).trans (by rw [mul_comm, ← add_mul]; gcongr; simp)
  rw [Real.exp_nat_mul, Spot.abs, house_pow, pow_right_comm]; exact pow_le_pow_left₀ (Spot.abs_nonneg none _) (k none) _

theorem exists_diagonal [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] [∀ i, DecidableEq (ι'' i)] {a : ∀ i, Matrix (ι' i) (ι i) Qbar}
    {c : ∀ i, Matrix (ι'' i) (ι i) Qbar} (h : Entries Adm a) (h' : Entries Adm c) (p : τ.Poly fun i => card (ι i))
    (inj : ∀ i x, a i *ᵥ x = 0 → c i *ᵥ x = 0 → x = 0) (m : ℕ) :
    ∃ (P : ∀ i, Finset (ι'' i)) (b : ∀ i, Matrix (ι i) (P i) Qbar) (d : ∀ i, P i → ℕ) (C : ℝ), Entries Adm b ∧ ∀ᶠ i in τ.𝒰,
      m * card (ι i) ≤ (m + 1) * (card (ι' i) + card (P i)) ∧ (∀ j, d i j ≠ 0 ∧ d i j ≤ Real.exp (C * τ.N i)) ∧ a i * b i = 0 ∧
        (c i).submatrix ((↑) : P i → _) id * b i = diagonal fun j => (d i j : Qbar) := by
  obtain ⟨K, _, _, e, d, C, n, one, int⟩ := (h.fromRows h').exists_integers
  obtain ⟨r, piv⟩ := exists_pivots K m
  have pos : 0 < C := by positivity
  have : ∀ᶠ i in τ.𝒰, ∃ (P : Finset (ι'' i)) (b : ι'' i → ι i → 𝓞 K) (z : ι'' i → ℕ), (∀ j ∈ P, ∀ u, house (b j u : K) ≤ Real.exp (r * C * τ.N i)) ∧
      m * card (ι i) ≤ (m + 1) * (card (ι' i) + card P) ∧ (∀ j : P, z j ≠ 0 ∧ z j ≤ Real.exp (r * C * τ.N i)) ∧
      let b : Matrix (ι i) P Qbar := (d : Qbar) ^ τ.N i • .of fun u j => e (b j u)
      a i * b = 0 ∧ (c i).submatrix ((↑) : P → _) id * b = diagonal fun j : P => (z j : Qbar) := by
    filter_upwards [int, (Real.tendsto_exp_atTop.comp (τ.tendsto_cast.const_mul_atTop pos)).eventually piv, p.le_exp pos] with i int piv q
    choose g eq le using int
    have key (x : ι i → 𝓞 K) k : e ((Matrix.of g *ᵥ x) k) = d ^ τ.N i * (fromRows (a i) (c i) *ᵥ fun u => e (x u)) k := by
      simp only [mulVec, dotProduct, map_sum, map_mul, of_apply, eq, Finset.mul_sum, mul_assoc]
    obtain ⟨P, l, k⟩ := piv (.of g) q le fun x z => by
      have := inj i (fun u => e (x u)) (funext fun k => by simpa [z, n] using key x (.inl k)) (funext fun k => by simpa [z, n] using key x (.inr k))
      simpa [funext_iff] using this
    simp only [Function.comp, ← Real.exp_nat_mul, ← mul_assoc] at k
    choose! b z s s' ker diag off using k
    refine ⟨P, b, z, s, by simpa using l, fun j => s' j j.2, ?_, ?_⟩ <;> ext k j <;> rw [Matrix.mul_smul]
    · exact (key (b j) (.inl k)).symm.trans (by simp [ker j j.2])
    · refine (key (b j) (.inr k)).symm.trans ?_
      obtain rfl | n := eq_or_ne k j
      · simp [diag k k.2]
      · simp [off j j.2 k k.2 (by simpa), n]
  obtain ⟨P, k⟩ := skolem.1 this
  obtain ⟨b, k⟩ := skolem.1 k
  obtain ⟨z, k⟩ := skolem.1 k
  refine ⟨P, _, fun i j => z i j, _, ?_, k.mono fun _ h => h.2⟩
  exact (Entries.of_admissible e (a := fun i => .of fun u (j : P i) => (b i j u : K))
    (Adic.Below.of_isIntegral (k.mono fun i h u (j : P i) => ⟨(b i j u).2, h.1 j j.2 u⟩)).admissible).smul (.pow _ ⟨1, by simp⟩)

end RankTwoForms.Planes.Siegel
