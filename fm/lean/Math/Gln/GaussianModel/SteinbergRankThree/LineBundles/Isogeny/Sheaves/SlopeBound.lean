import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.SlopeBound.PrimitiveLine
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Topology Sheaf.Bound Code
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B : Subsheaf K ν ι} {s : ν → ℤ}

theorem Bound.exists_primitive (z : s ≠ 0) : ∃ (k : ℕ) (t w : ν → ℤ), 0 < k ∧ s = k • t ∧ w ⬝ᵥ t = -1 := by
  obtain ⟨w, e⟩ := Finset.gcd_eq_sum_mul .univ s
  obtain ⟨k, h⟩ := Int.eq_ofNat_of_zero_le (Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := .univ) (f := s)))
  choose t ht using fun i => h ▸ Finset.gcd_dvd (f := s) (Finset.mem_univ i)
  obtain rfl : s = k • t := funext ht
  have p : k ≠ 0 := by rintro rfl; simp at z
  refine ⟨k, t, -w, by omega, rfl, mul_left_cancel₀ (Int.natCast_ne_zero.2 p) ?_⟩
  replace e : k = k • t ⬝ᵥ w := h.symm.trans e
  rw [smul_dotProduct, dotProduct_comm, nsmul_eq_mul] at e
  simp [← e]

theorem dim_le_gain (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (f) (z : s ≠ 0) : ∃ G ∈ generic (Point ν), ∀ x ∈ G,
    ∀ (n : ℤ) (c) (α : Type) [Fintype α] (y : α → ℂ), Apart (τ f) y → (∀ j, x + ray f s (y j) ∈ G) →
      dim (sections V B f s x n c ⊓ ⨅ j, through (y j) (A.at (x + ray f s (y j)))) ≤
        dim (sections V A f s x n c) + gain V A B (.line f fun i => s i) (Fintype.card α - n - 8 * (s ⬝ᵥ s : ℤ)) := by
  obtain ⟨k, s, w, p, rfl, hw⟩ := exists_primitive z
  have k₀ : (k : ℂ) ≠ 0 := mod_cast p.ne'
  have s₁ : 1 ≤ s ⬝ᵥ s := lt_of_le_of_ne' (a := s ⬝ᵥ s) (b := 0) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun e => by simp [dotProduct_self_eq_zero.1 e] at hw
  obtain ⟨u, apu, hu⟩ := exists_apart (τ f) ℕ (generic_line.1 ((pulls_slide a f s w).and ((eventually_slide a.periodic f s w 0).and
    (eventually_countable_forall.2 fun r => eventually_slide (good a) f s w (period (τ f) r)))))
  replace hu j := not_not.1 (hu j)
  let G x := Good V A x ∧ ∀ j, eval f (w, u j) x ∉ periods (τ f)
  have g : ∀ᶠ x in generic (Point ν), G x := (good a).and <| eventually_countable_forall.2 fun j =>
    (tendsto_generic (differentiable_eval f (w, u j)) fun t => ⟨0 + ray f s (eval f (w, u j) 0 - t), by rw [eval_ray]; simp [rate, hw]⟩).eventually
      (p := (· ∉ periods (τ f))) (generic_line.2 (by simpa using countable_periods (τ f)))
  suffices h : ∀ ε > (0 : ℝ), ∀ᶠ x in generic (Point ν), ∀ (d n : ℤ) (c) (α : Type) [Fintype α] (y : α → ℂ), Apart (τ f) y →
      (∀ j, G (x + ray f (k • s) (y j))) → d = n - Fintype.card α → dim (sectionsInSubAtPoints V A B f (k • s) x n c y) ≤
        dim (sections V A f (k • s) x n c) + k ^ 2 * (gain V A B (.line f fun i => s i) (-(d / k ^ 2 : ℤ) - 2) + ε) by
    refine ⟨_, g.and (eventually_countable_forall.2 fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))), fun x hx n c α _ y ap hy => ?_⟩
    refine (ge_of_tendsto' (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).const_mul _).const_add _)
      fun m => hx.2 m _ n c α y ap (fun j => (hy j).1) rfl).trans (add_le_add le_rfl ?_)
    have e : (Cls.line f fun i => ((k • s) i : ℤ)) = (k ^ 2 : ℝ) • Cls.line f fun i => s i := by
      simp only [Cls.line, ← Pi.single_smul]; congr 1; ext; simp [Matrix.vecMulVec_apply]; ring
    rw [add_zero, ← gain_smul (sq_nonneg _), ← e]
    refine antitone_gain a l (Bound.line_nonneg _ _) ?_
    have : Fintype.card α - n - 8 * (k • s ⬝ᵥ k • s) ≤ k ^ 2 * (-((n - Fintype.card α) / k ^ 2) - 2) := by
      rw [smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul]
      nlinarith [Int.mul_ediv_self_le (x := n - Fintype.card α) (k := k ^ 2) (by positivity), sq_nonneg (k : ℤ)]
    exact_mod_cast this
  refine fun ε q => eventually_countable_forall.2 fun d => ?_
  obtain ⟨n₀, h₀⟩ := a.dim_le f s (half_pos q)
  obtain ⟨m, m₀, m₁, m₂⟩ := ((eventually_ge_atTop n₀).and ((eventually_ge_atTop (d / k ^ 2 + 1)).and
    (eventually_all.2 fun i => eventually_gt_atTop (-(V i).deg f s)))).exists
  obtain ⟨N, hN⟩ := Int.le.dest m₁
  filter_upwards [h₀, good a, Bound.sections_le V l, generic_along (ray_differentiable f s) b.periodic, eventually_countable_forall.2 fun j => (hu j).2.1,
    eventually_countable_forall.2 fun j => eventually_countable_forall.2 (hu j).2.2, eventually_all.2 fun r : Fin k × Fin k =>
      dim_le_primitive (n := m) a b l hw (fun i => by linarith [m₂ i]) (-smallPeriod (τ f) r / k) (apu.comp (Fin.val_injective (n := N)))
        (fun j => (hu j).1) (half_pos q)] with x h₀ hx le pb pa ga h n c α _ y ap hy e
  have e₁ := dim_le_move (n := n) (n' := k ^ 2 * m) (y' := fun j : Fin N × Fin k × Fin k => (eval f (w, u j.1) x + smallPeriod (τ f) j.2) / k) (le f _) hx
    (fun j => (hy j).1) (fun j => by rw [Bound.ray_mul, mul_div_cancel₀ _ k₀]; exact ga ..) ap (fun j r o => (hy j).2 r.1 (by
      convert sub_mem (int_mul_mem_periods k o) (smallPeriod_mem r.2)
      simp only [eval_ray, rate, ite_true, dotProduct_smul, hw]; simp; field_simp; ring)) (by
      have := Int.lt_mul_ediv_self_add (x := d) (k := k ^ 2) (by positivity)
      rw [← e, ← hN]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; linarith) c (k * eval f (-m • w, 0) x)
  have e₂ := dim_le_split (A := A) p pb (y := fun j : Fin N => eval f (w, u j) x) (fun j => by simpa only [add_zero, Bound.Periodic] using pa j) m
    (eval f (-m • w, 0) x)
  have e₃ (r : Fin k × Fin k) : dim (sectionsInSubAtPoints V A B f s x m (eval f (-m • w, 0) x - smallPeriod (τ f) r / k) fun j : Fin N => eval f (w, u j) x) ≤
      m * rk A + degree V A f s + gain V A B (.line f fun i => s i) (-(d / k ^ 2 : ℤ) - 2) + ε := by
    have := h r fun j => by simpa using ga j 0
    rw [show eval f (-m • w, -smallPeriod (τ f) r / k) x = eval f (-m • w, 0) x - smallPeriod (τ f) r / k by simp only [eval]; ring,
      show (Fintype.card (Fin N) - m - 1 : ℝ) = -(d / k ^ 2 : ℤ) - 2 by rw [← hN, Fintype.card_fin]; push_cast; ring] at this
    exact this.trans (by linarith [h₀ m m₀ (eval f (-m • w, 0) x - smallPeriod (τ f) r / k)])
  replace e₂ := e₂.trans (Finset.sum_le_card_nsmul _ _ _ fun r _ => e₃ r)
  have e₄ : degree V A f (k • s) = k ^ 2 * degree V A f s := by
    simp only [a.degree_eq, deg_line_eq, Finset.mul_sum]; congr! 2; simp; ring
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul (α := ℝ)] at e₂
  rw [e₄] at e₁
  push_cast at e₁ e₂
  linarith

theorem Bound.tendsto_gain (a : Algebraic V A) (l : A ≤ B) {Z : Cls ν} (z : Z.Nonneg)
    (h : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ S in 𝓝 A, Algebraic V S → (cls V S).deg Z ≤ (cls V A).deg Z + ε) : Tendsto (gain V A B Z) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε p => .of_forall fun u => p.trans_le (gain_nonneg a l z u), fun ε p => ?_⟩
  obtain ⟨δ, q, h⟩ := Metric.eventually_nhds_iff.1 (h (half_pos p))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (gain V A B Z 0 / δ)] with u h₀ h₁
  refine (gain_le a l fun S m => ?_).trans_lt (half_lt_self p)
  obtain k | k := lt_or_ge (dist S A) δ
  · have : (cls V S - cls V A).deg Z = (cls V S).deg Z - (cls V A).deg Z := map_sub (against Z) ..
    nlinarith [h k m.1, rk_mono m.2.1]
  · rw [dist_comm, dist_of_le m.2.1] at k
    nlinarith [le_gain z m 0, (div_le_iff₀ q).1 h₁]

theorem tendsto_gain_zero (a : Algebraic V A) (l : A ≤ B) (f) (s : ν → ℤ) : Tendsto (gain V A B (.line f fun i => s i)) atTop (𝓝 0) :=
  Bound.tendsto_gain a l (Bound.line_nonneg _ _) (a.semicontinuous_line f s)

theorem Algebraic.dim_apart_le (a : Algebraic V A) (f) (z : s ≠ 0) : ∃ G ∈ generic (Point ν), ∀ ε > (0 : ℝ), ∃ m : ℕ, ∀ x ∈ G,
    ∀ (n : ℤ) (c) (α : Type) [Fintype α] (y : α → ℂ), Apart (τ f) y → (∀ j, x + ray f s (y j) ∈ G) → n + m ≤ Fintype.card α →
      dim (sections V (⊤ : Subsheaf K ν ι) f s x n c ⊓ ⨅ j, through (y j) (A.at (x + ray f s (y j)))) ≤ dim (sections V A f s x n c) + ε := by
  obtain ⟨G, g, h⟩ := dim_le_gain a algebraic_top le_top f z
  refine ⟨G, g, fun ε p => ?_⟩
  obtain ⟨u, hu⟩ := eventually_atTop.1 ((tendsto_gain_zero a le_top f s).eventually (ge_mem_nhds p))
  obtain ⟨m, hm⟩ := exists_nat_ge (u + 8 * (s ⬝ᵥ s : ℤ))
  refine ⟨m, fun x hx n c α _ y ap hy k => (h x hx n c α y ap hy).trans (add_le_add le_rfl (hu _ ?_))⟩
  have : (n : ℝ) + m ≤ Fintype.card α := mod_cast k
  linarith
