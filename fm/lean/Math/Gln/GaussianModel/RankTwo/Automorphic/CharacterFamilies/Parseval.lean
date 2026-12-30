import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.BoundedGenerators

noncomputable section
namespace Automorphic.Family
open NumberField Finset Filter ComplexConjugate
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {ι : Type} {s : Finset ι} {ν : ι → 𝓞 F} {U H : Finset (𝓞 F)} {M : ℝ}

theorem exists_chars : ∃ (J : ℕ → Type) (_ : ∀ m, Fintype (J m)) (_ : ∀ m, Nonempty (J m)) (θ : ∀ m, J m → AddChar (𝓞 F) Circle),
    ∀ a b, ∀ᶠ m in atTop, ∑ j, (θ m j a * conj (θ m j b : ℂ)) = if a = b then (Fintype.card (J m) : ℂ) else 0 := by
  have (m : ℕ) := finite_residues (F := F) m.succ_ne_zero
  have (m : ℕ) := Fintype.ofFinite (𝓞 F ⧸ Ideal.span {(m.succ : 𝓞 F)})
  refine ⟨fun m => AddChar (𝓞 F ⧸ Ideal.span {(m.succ : 𝓞 F)}) ℂ, inferInstance, inferInstance,
    fun m j => (AddChar.circleEquivComplex.symm j).compAddMonoidHom (Ideal.Quotient.mk _).toAddMonoidHom, fun a b => ?_⟩
  filter_upwards [eventually_all.2 fun w : InfinitePlace F => tendsto_natCast_atTop_atTop.eventually_gt_atTop (w (a - b : 𝓞 F))] with m h
  convert AddChar.sum_apply_eq_ite (Ideal.Quotient.mk (.span {(m.succ : 𝓞 F)}) (a - b)) using 2 with j
  · rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]; rfl
  · rw [Ideal.Quotient.eq_zero_iff_dvd, ← sub_eq_zero]
    exact ⟨fun e => e ▸ dvd_zero _, fun d => eq_zero_of_dvd d fun w => (h w).trans (by simp)⟩
  · simp

def Bilinear (s : Finset ι) (ν : ι → 𝓞 F) (U H : Finset (𝓞 F)) (Ψ : ι → 𝓞 F → ℂ) (M : ℝ) : Prop := ∀ (f : ι → ℂ) (g : 𝓞 F → ℂ),
  ‖∑ i ∈ s, ∑ μ ∈ U, f i * g (μ - ν i) * Ψ i μ‖ ≤ M * (∑ i ∈ s, ‖f i‖ ^ 2 + ∑ h ∈ H, ‖g h‖ ^ 2)

theorem parseval {J : Type} [Fintype J] {θ : J → ι → ℂ} {n : ℕ} (h : ∀ a ∈ s, ∀ b ∈ s, ∑ j, θ j a * conj (θ j b) = if a = b then (n : ℂ) else 0)
    (f : ι → ℂ) : ∑ j, ‖∑ i ∈ s, f i * conj (θ j i)‖ ^ 2 = n * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul', map_sum, sum_mul_sum, map_mul, Complex.conj_conj]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a m => ?_
  rw [sum_comm, sum_congr rfl (g := fun b => conj (f a) * f b * if a = b then (n : ℂ) else 0) fun b k => by
    rw [← h a m b k, mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  simp [m, mul_comm]

theorem bilinear_of_chars (inj : Set.InjOn ν s) (sub : ∀ i ∈ s, ∀ μ ∈ U, μ - ν i ∈ H) {β : 𝓞 F → ℂ}
    (le : ∀ θ : AddChar (𝓞 F) Circle, ‖∑ μ ∈ U, β μ * θ μ‖ ≤ M) : Bilinear s ν U H (fun _ => β) M := fun f g => by
  obtain ⟨J, _, _, θ, h⟩ := exists_chars (F := F)
  have p := (norm_nonneg _).trans (le 1)
  obtain ⟨m, a, b, c⟩ := ((s.eventually_all.2 fun a _ => s.eventually_all.2 fun b _ => h (ν a) (ν b)).and
    ((H.eventually_all.2 fun a _ => H.eventually_all.2 fun b _ => h a b).and
      (s.eventually_all.2 fun i _ => U.eventually_all.2 fun μ _ => H.eventually_all.2 fun b _ => h (μ - ν i) b))).exists
  replace a := parseval (s := s) (θ := fun j i => θ m j (ν i)) (fun i p j q => (a i p j q).trans (if_congr (inj.eq_iff p q) rfl rfl)) f
  replace b := parseval (s := H) (θ := fun j i => θ m j i) (n := Fintype.card (J m)) (fun i p j q => by convert b i p j q) g
  have e : Fintype.card (J m) * ∑ i ∈ s, ∑ μ ∈ U, f i * g (μ - ν i) * β μ =
      ∑ j, (∑ i ∈ s, f i * conj (θ m j (ν i) : ℂ)) * ((∑ μ ∈ U, β μ * θ m j μ) * ∑ h ∈ H, g h * conj (θ m j h : ℂ)) := by
    simp only [sum_mul_sum]
    simp only [mul_sum, sum_comm (s := (univ : Finset (J m)))]
    refine sum_congr rfl fun i p => sum_congr rfl fun μ q => ?_
    trans ∑ h ∈ H, f i * g h * β μ * if μ - ν i = h then (Fintype.card (J m) : ℂ) else 0
    · simp [sub i p μ q, mul_comm]
    refine sum_congr rfl fun h r => ?_
    rw [← c i p μ q h r, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]; ring
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := J m)))
  rw [mul_left_comm, mul_add, ← a, ← b, ← Complex.norm_natCast, ← norm_mul, e, ← sum_add_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  grw [norm_mul, norm_mul, le, mul_left_comm]
  have (x y : ℝ) : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  exact mul_le_mul_of_nonneg_left (this ..) p

theorem Bilinear.sum_moduli {Ψ : ι → 𝓞 F → ℂ} (h : Bilinear s ν U H Ψ M) (p : 0 ≤ M) {Q : Finset (Place F)} {d : ℕ}
    (few : ∀ μ ∈ H, μ ≠ 0 → #{𝔮 ∈ Q | μ ∈ 𝔮.asIdeal} ≤ d) (mem : ∀ i ∈ s, ν i ∈ H ∧ ν i ≠ 0) {f : ι → ℂ} (le : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ∑ 𝔮 ∈ Q, ‖∑ i ∈ s, f i * ∑ μ ∈ U, ((if ν i ∉ 𝔮.asIdeal ∧ μ - ν i ∈ 𝔮.asIdeal then 1 else 0) - if μ = ν i then 1 else 0) * Ψ i μ‖ ≤
      M * (#s + #H * d ^ 2) + M * (#s * d + (#H * d + #Q)) := by
  let D (𝔮 : Place F) (h : 𝓞 F) : ℂ := if h ∈ 𝔮.asIdeal then 1 else 0
  let E (𝔮 : Place F) (h : 𝓞 F) : ℂ := if h = 0 then 0 else D 𝔮 h
  have count (h) : ∑ 𝔮 ∈ Q, ‖D 𝔮 h‖ = #{𝔮 ∈ Q | h ∈ 𝔮.asIdeal} := by simp [D, apply_ite norm]
  have sq (𝔮 h) : ‖D 𝔮 h‖ ^ 2 = ‖D 𝔮 h‖ := by simp [D, apply_ite norm]
  trans ∑ 𝔮 ∈ Q, (‖∑ i ∈ s, ∑ μ ∈ U, f i * E 𝔮 (μ - ν i) * Ψ i μ‖ + ‖∑ i ∈ s, ∑ μ ∈ U, f i * D 𝔮 (ν i) * D 𝔮 (μ - ν i) * Ψ i μ‖)
  · refine sum_le_sum fun 𝔮 _ => .trans (congrArg norm ?_).le (norm_sub_le ..)
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun μ _ => ?_
    by_cases a : μ = ν i <;> by_cases b : ν i ∈ 𝔮.asIdeal <;> simp [D, E, a, b, sub_eq_zero]
  rw [sum_add_distrib]
  refine add_le_add ?_ ((sum_le_sum fun 𝔮 _ => h _ _).trans ?_)
  · choose ε one e using fun 𝔮 => Complex.exists_norm_eq_mul_self (∑ i ∈ s, ∑ μ ∈ U, f i * E 𝔮 (μ - ν i) * Ψ i μ)
    refine .trans ?_ ((h f fun h => ∑ 𝔮 ∈ Q, ε 𝔮 * E 𝔮 h).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) p))
    · refine (Real.le_norm_self _).trans ((Complex.norm_real _).ge.trans (congrArg norm ?_).le)
      simp only [Complex.ofReal_sum, e, mul_sum, sum_mul, sum_comm (s := Q)]
      congr! 3; ring
    · simpa using sum_le_sum fun i m => pow_le_one₀ (n := 2) (norm_nonneg _) (le i m)
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun μ m => ?_
    by_cases z : μ = 0
    · simp [E, z]
    grw [norm_sum_le, ← few μ m z]; simp [E, z, one, count]
  rw [← mul_sum, sum_add_distrib, sum_comm, sum_comm (s := Q)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) p
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i m => ?_
    simp only [norm_mul, mul_pow, sq, ← mul_sum, count]
    grw [le i m, few _ (mem i m).1 (mem i m).2]; simp
  trans ∑ μ ∈ H, (d + if μ = 0 then #Q else 0 : ℝ)
  · refine sum_le_sum fun μ m => ?_
    simp only [sq, count]
    split_ifs with z
    exacts [mod_cast (card_filter_le ..).trans le_add_self, by simpa using few μ m z]
  · simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_ite, Nat.cast_zero, sum_ite_eq']; split_ifs <;> simp

end Automorphic.Family
