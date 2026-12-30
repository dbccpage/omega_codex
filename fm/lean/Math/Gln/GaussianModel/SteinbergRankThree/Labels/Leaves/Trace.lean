import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.FunctionalMatrices
import Mathlib.RingTheory.Trace.Basic

namespace SteinbergRankThree
open Maass Half Filter Matrix

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {V W : σ → Type} {μ : ∀ i, (P → Cl) → Matrix (V i) (W i) Cl} {ρ : ℕ} {θ : ℝ} {𝕜 : Coef} {f : P → Cl}

theorem exists_conjugate_point (τ : Cl ≃ₐ[ℚ_[ℓ]] Cl) {z : P} (m : z ∈ region P ρ) : ∃ y ∈ region P ρ, ∀ f : P → Cl, IsFn ⊥ f → f y = τ (f z) := by
  have n (x) : ‖τ x‖₊ = ‖x‖₊ := NNReal.eq (spectralNorm_eq_of_equiv τ x).symm
  have w (a) (h : a ∈ walls (P := P)) : (a fun j => τ (coord z j)) = τ (a (coord z)) := by
    obtain ⟨c, -, e⟩ := Leaf.isWall a h
    simp [e, Algebra.smul_def]
  obtain ⟨y, e⟩ := (exists_coord (P := P) fun j => τ (coord z j)).2 fun a h => by simpa [w a h] using wall_ne_zero h z
  refine ⟨y, ⟨by simpa only [e, n] using m.1, fun a h => by rw [e, w a h, ← map_inv₀, n]; exact m.2 a h⟩, fun f h => ?_⟩
  induction h using IsFn.induction with
  | const c h => obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 h; exact (τ.commutes c).symm
  | coord j => simp only [e]
  | wall a h => simp only [e, w a h, map_inv₀]
  | add f g _ _ a b => simp only [a, b, map_add]
  | mul f g _ _ a b => simp only [a, b, map_mul]

theorem Half.IsFn.exists_sum_basis {α : Type} [Fintype α] (b : Module.Basis α ℚ_[ℓ] 𝕜.field) (h : IsFn 𝕜 f) :
    ∃ g : α → P → Cl, (∀ k, IsFn ⊥ (g k)) ∧ ∀ z, f z = ∑ k, b k * g k z := by
  let p (f : P → Cl) := ∃ g : α → P → Cl, (∀ k, IsFn ⊥ (g k)) ∧ ∀ z, f z = ∑ k, b k * g k z
  have pure (c : 𝕜.field) {f : P → Cl} (h : IsFn ⊥ f) : p fun z => c * f z := ⟨fun k z => b.repr c k • f z, fun _ => h.smul _, fun z => by
    conv_lhs => rw [← b.sum_repr c]
    simp [-Module.Basis.sum_repr, Finset.sum_mul]⟩
  have sum {f : α → P → Cl} (h : ∀ x, p (f x)) : p fun z => ∑ x, f x z := by
    choose g a e using h
    exact ⟨fun k z => ∑ x, g x k z, fun k => .sum fun x _ => a x k, fun z => by simp only [e, Finset.mul_sum]; exact Finset.sum_comm⟩
  change p f
  induction h using IsFn.induction with
  | const c h => simpa using pure ⟨c, h⟩ isFn_one
  | coord j => simpa using pure 1 (isFn_coord j)
  | wall a h => simpa using pure 1 (isFn_wall_inv h)
  | add f f' _ _ x y =>
    obtain ⟨⟨g, a, e⟩, g', a', e'⟩ := And.intro x y
    exact ⟨_, fun k => (a k).add (a' k), fun z => by simp only [e, e', mul_add, Finset.sum_add_distrib]⟩
  | mul f f' _ _ x y =>
    obtain ⟨⟨g, a, e⟩, g', a', e'⟩ := And.intro x y
    convert sum fun j => sum fun k => pure (b j * b k) ((a j).mul (a' k)) using 2
    simp only [e, e', Finset.sum_mul_sum, MulMemClass.coe_mul, mul_mul_mul_comm]

variable (P 𝕜) in
theorem exists_rational_parts : ∃ (n : ℕ) (b : Fin n → Cl), ∃ C > (0 : ℝ), ∀ f : P → Cl, IsFn 𝕜 f → ∃ g : Fin n → P → Cl, (∀ k, IsFn ⊥ (g k)) ∧
    (∀ z, f z = ∑ k, b k * g k z) ∧ ∀ ρ B, (∀ z ∈ region P ρ, ‖f z‖ ≤ B) → ∀ k, ∀ z ∈ region P ρ, ‖g k z‖ ≤ C * B := by
  let b := Module.finBasis ℚ_[ℓ] 𝕜.field
  obtain ⟨C, c⟩ := Finite.exists_le fun k => ∑ τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl, ‖τ (b.traceDual k)‖
  refine ⟨_, fun k => b k, C ⊔ 1, by positivity, fun f h => ?_⟩
  obtain ⟨g, a, e⟩ := h.exists_sum_basis b
  refine ⟨g, a, e, fun ρ B l k z m => ?_⟩
  have x (τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl) : ‖∑ j, τ (b j) * g j z‖ ≤ B := by
    let τ' := AlgEquiv.ofBijective (τ.liftNormal Cl) (AlgHom.normal_bijective ..)
    have t (x : 𝕜.field) : τ' x = τ x := τ.liftNormal_commutes Cl x
    obtain ⟨y, m, v⟩ := exists_conjugate_point τ'.symm m
    have : ‖τ' (f y)‖ ≤ B := (spectralNorm_eq_of_equiv τ' _).symm.trans_le (l y m)
    simpa only [e, v _ (a _), map_sum, map_mul, t, AlgEquiv.apply_symm_apply] using this
  have y : g k z = ∑ τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl, τ (b.traceDual k) * ∑ j, τ (b j) * g j z := by
    simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul]
    simp
  have p := (norm_nonneg _).trans (l z m)
  grw [y, norm_sum_le, ← le_sup_left, ← c k, Finset.sum_mul]
  gcongr with τ
  grw [norm_mul, x]

theorem Acts.smallOn (h : Acts μ) (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral ⊥ (region P ρ), ∀ u v, ‖μ i f u v‖ ≤ (ℓ : ℝ) ^ (-θ * σ.N i)) :
    SmallOn ρ θ μ := fun 𝕜 => by
  obtain ⟨n, b, C, c, e⟩ := exists_rational_parts P 𝕜
  have one : (1 : ℝ) < ℓ := one_lt_ell
  refine ⟨∑ k, ‖b k‖ * ℓ * C, l.mono fun i l f a B p m u v => ?_⟩
  obtain ⟨g, a, e, s⟩ := e f a
  obtain ⟨j, lo, hi⟩ := exists_mem_Ioc_zpow (mul_pos c p) one
  have sum (s : Finset (Fin n)) : (μ i fun z => ∑ k ∈ s, b k * g k z) = ∑ k ∈ s, b k • μ i (g k) := by
    obtain ⟨𝕜, m⟩ := Coef.exists_subset (Set.finite_range b)
    have x (k) : IsFn 𝕜 fun z => b k * g k z := (isFn_const (m ⟨k, rfl⟩)).mul ((a k).mono bot_le)
    induction s using Finset.cons_induction with
    | empty => simpa using h.map_smul i 0 (isFn_zero (𝕜 := ⊥))
    | cons k s _ ih => simp only [Finset.sum_cons, h.map_add i (x k) (.sum fun k _ => x k), ih, h.map_smul i _ (a k)]
  grw [funext e, sum, Matrix.sum_apply, norm_sum_le, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have x := l (fun z => (ℓ : Cl) ^ (j + 1) * g k z) (mem_Integral.2 ⟨(isFn_const (zpow_mem (natCast_mem ..) _)).mul (a k), fun z r => by
    rw [← NNReal.coe_le_one, coe_nnnorm, norm_mul, norm_zpow, norm_ell, _root_.inv_zpow, inv_mul_le_one₀ (by positivity)]
    exact (s ρ B m k z r).trans hi⟩) u v
  rw [h.map_smul i _ (a k), Matrix.smul_apply, smul_eq_mul, norm_mul, norm_zpow, norm_ell, _root_.inv_zpow, inv_mul_le_iff₀ (by positivity),
    zpow_add_one₀ (by positivity)] at x
  grw [Matrix.smul_apply, smul_eq_mul, norm_mul, x, lo.le]
  exact le_of_eq (by ring)

end SteinbergRankThree
