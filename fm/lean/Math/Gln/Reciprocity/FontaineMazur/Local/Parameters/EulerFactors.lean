import Gln.Reciprocity.FontaineMazur.Local.Parameters.Basic
import Gln.Reciprocity.FontaineMazur.Local.Parameters.BlockEulerFactor

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters.Parameter

variable {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {P Q : Parameter 𝔔} {p : Nat.Primes}
  {θ θ' : ℝ} {j : ℕ} {φ : (𝔔 p).group}

theorem trace_tensor (P Q : Parameter 𝔔) (p j φ) : (P.tensor Q).trace p j φ = P.trace p j φ * Q.trace p j φ := by
  simp only [trace, tensor, Multiset.map_bind, Multiset.sum_bind, Block.sum_tensor, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem rank_tensor (P Q : Parameter 𝔔) : (P.tensor Q).rank = P.rank * Q.rank := by
  have e (a b : RealType) : ((a.tensor b).map (·.angles.card)).sum = a.angles.card * b.angles.card := by cases a <;> cases b <;> rfl
  simp only [rank, angles, tensor, Multiset.card_bind, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, e,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem trace_one_eq_sum (P : Parameter 𝔔) (p) : P.trace p 0 1 = (((P.finite p).map (·.rank)).sum : ℕ) := by
  simp [trace, Block.traceOn, Block.rank]

theorem IsBounded.trace_one (h : P.IsBounded θ) (p) : P.trace p 0 1 = P.rank := by rw [trace_one_eq_sum, h.rank_eq]

theorem forall_finite_tensor {A : Block (𝔔 p) → Prop} (h : ∀ a ∈ P.finite p, ∀ b ∈ Q.finite p, ∀ k, A (a.term b k)) :
    ∀ c ∈ (P.tensor Q).finite p, A c := by
  simp only [tensor, Block.tensor, Multiset.mem_bind, Multiset.mem_map]
  rintro _ ⟨a, m, b, m', k, -, rfl⟩
  exact h a m b m' k

theorem IsBounded.tensor (h : P.IsBounded θ) (k : Q.IsBounded θ') : (P.tensor Q).IsBounded (θ + θ') where
  rank_eq p := Nat.cast_injective (R := ℂ) <| by
    rw [← trace_one_eq_sum, trace_tensor, h.trace_one, k.trace_one, rank_tensor, Nat.cast_mul]
  unramified := by
    filter_upwards [h.unramified, k.unramified] with p x y
    refine forall_finite_tensor fun a m b m' _ => ⟨by simp [Block.term, (x a m).1, (y b m').1], fun φ deg => ?_⟩
    exact (congrArg₂ (Matrix.kroneckerMap (· * ·)) ((x a m).2 φ deg) ((y b m').2 φ deg)).trans Matrix.one_kronecker_one
  mirror p := by
    simp only [Parameter.tensor]
    conv_rhs => rw [← h.mirror p, ← k.mirror p]
    simp only [Multiset.map_bind, Multiset.bind_map, Block.tensor_mirror]
  mirror_real := by
    simp only [Parameter.tensor]
    conv_rhs => rw [← h.mirror_real, ← k.mirror_real]
    simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, map_add, neg_add]
  shift p := forall_finite_tensor fun a m b m' _ => (abs_add_le ..).trans_lt (add_lt_add (h.shift p a m) (k.shift p b m'))
  shift_real := by
    simp only [Parameter.tensor, Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨a, m, b, m', _, -, rfl⟩
    exact (abs_add_le ..).trans_lt (add_lt_add (h.shift_real a m) (k.shift_real b m'))

theorem IsBounded.card_roots (h : P.IsBounded θ) (p) : (P.roots p).card ≤ P.rank := by
  rw [← h.rank_eq p, roots, Multiset.card_bind]
  exact Multiset.sum_map_le_sum_map _ _ fun a _ => a.card_roots.trans_le (Nat.le_mul_of_pos_right _ a.power.succ_pos)

theorem eventually_rep_eq_one (P : Parameter 𝔔) (p) : ∀ᶠ φ in 𝓝 1, ∀ a ∈ P.finite p, a.rep φ = 1 :=
  (P.finite p).finite_toSet.eventually_all.2 fun a _ => a.smooth

theorem trace_congr {ψ} (h : ∀ a ∈ P.finite p, (a.rep φ).trace = (a.rep ψ).trace) (j : ℕ) : P.trace p j φ = P.trace p j ψ :=
  congrArg Multiset.sum (Multiset.map_congr rfl fun a m => by simp only [Block.traceOn, h a m])

theorem isLocallyConstant_trace (P : Parameter 𝔔) (p j) : IsLocallyConstant (P.trace p j) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun φ =>
    ((P.finite p).finite_toSet.eventually_all.2 fun a _ => (a.isLocallyConstant.comp Matrix.trace).eventually_eq φ).mono
      fun _ h => trace_congr h j

theorem trace_conj (P : Parameter 𝔔) (p j x φ) : P.trace p j (x⁻¹ * φ * x) = P.trace p j φ :=
  trace_congr (fun a _ => a.trace_conj x φ) j

variable [IsGalois ℚ Ω]

theorem IsBounded.norm_root (h : P.IsBounded θ) {α : ℂ} (m : α ∈ P.roots p) : ‖α‖ < ((p : ℕ) : ℝ) ^ θ := by
  obtain ⟨a, m, k⟩ := Multiset.mem_bind.1 m
  rcases a.norm_root k with e | e
  · simpa [e] using Real.rpow_pos_of_pos (Nat.cast_pos.2 p.2.pos) θ
  rw [e, a.norm_scale]
  exact Real.rpow_lt_rpow_of_exponent_lt (mod_cast p.2.one_lt) (by
    push_cast; linarith [(abs_lt.1 (h.shift p a m)).1, a.power.cast_nonneg (α := ℝ)])

theorem IsUnramified.powerSum_eq (h : P.IsUnramified p) (deg : HasDegree j φ) : P.powerSum p j = P.trace p j φ := by
  rw [powerSum, roots, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  obtain ⟨zero, one⟩ := h a m
  rcases j.eq_zero_or_pos with rfl | pos
  · simp [Block.traceOn, zero, one φ deg, a.card_roots]
  rw [a.powerSum_eq pos, PrimeAbove.integral_congr (g := fun _ => (a.rep φ).trace) fun ψ k => by
    rw [← mul_inv_cancel_left φ ψ, map_mul, one _ (deg.inv_mul k), mul_one]]
  simp [Block.traceOn, zero, mul_comm]

theorem IsBounded.mul_integral_trace (h : P.IsBounded θ) (p : Nat.Primes) (pos : 0 < j) :
    (1 - ((p : ℕ) : ℂ) ^ j) * ∫ φ, P.trace p j φ ∂(𝔔 p).measure j =
      P.powerSum p j - ((P.roots p).map fun β : ℂ => ((p : ℕ) / conj β) ^ j).sum := by
  rw [roots, ← h.mirror p]
  simp only [powerSum, roots, trace]
  have cont (a : Block (𝔔 p)) : Continuous (a.traceOn (a.power + 1) j) := a.isLocallyConstant.continuous.matrix_trace.mul continuous_const
  induction P.finite p using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    rw [integral_add (PrimeAbove.integrable (cont a)) (PrimeAbove.integrable (continuous_multiset_sum _ fun a _ => cont a)),
      mul_add, ih, a.mul_integral pos]
    ring

theorem sameFactors_of_trace (a : P.IsBounded θ) (b : Q.IsBounded θ')
    (h : ∀ᶠ p in cofinite, ∀ j φ, HasDegree j φ → P.trace p j φ = Q.trace p j φ) : P.SameFactors Q := by
  filter_upwards [a.unramified, b.unramified, h] with p x y h j _
  obtain ⟨φ, deg⟩ := (𝔔 p).exists_degree j
  rw [x.powerSum_eq deg, y.powerSum_eq deg, h j φ deg]

theorem trace_eq_of_pos (h : ∀ j > 0, ∀ φ, HasDegree j φ → P.trace p j φ = Q.trace p j φ) (deg : HasDegree j φ) :
    P.trace p j φ = Q.trace p j φ := by
  rcases j.eq_zero_or_pos with rfl | pos
  swap; · exact h j pos φ deg
  obtain ⟨n, pos, one⟩ := exists_forall_pow ((P.eventually_rep_eq_one p).and (Q.eventually_rep_eq_one p))
  let e (β : ℂˣ) (i : ℕ) : ℂ := β ^ i
  have mem (R : Parameter 𝔔) : (fun i => R.trace p (i * n) φ) ∈ Submodule.span ℂ (.range e) := by
    simp only [trace]
    induction R.finite p using Multiset.induction with
    | empty => exact zero_mem (Submodule.span ℂ _)
    | cons a s ih =>
      convert add_mem (Submodule.smul_mem _ (a.rep φ).trace (sum_mem (t := .range (a.power + 1)) fun m _ =>
        Submodule.subset_span (Set.mem_range_self (f := e) (.mk0 _ (a.scale_ne_zero m) ^ n)))) ih using 1
      ext i; simp [Block.traceOn, e, pow_mul']
  obtain ⟨c, eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem (mem P) (mem Q))
  replace eq i : ∑ β ∈ c.support, c β * β ^ i = P.trace p (i * n) φ - Q.trace p (i * n) φ := by
    simpa [Finsupp.sum, e] using congrFun eq i
  have free : LinearIndependent ℂ e := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (fun β : ℂˣ => powersHom ℂ β)
    ((powersHom ℂ).injective.comp Units.val_injective)
  have zero := linearIndependent_iff'.1 free c.support (fun β => c β * β) <| funext fun i => by
    obtain ⟨ψ, k⟩ := (𝔔 p).exists_degree (i + 1)
    have := h ((i + 1) * n) (by positivity) _ ((k.pow n).mul deg)
    rw [trace_congr (P := P) (ψ := φ) fun a m => by rw [map_mul, (one ψ).1 a m, one_mul],
      trace_congr (P := Q) (ψ := φ) fun a m => by rw [map_mul, (one ψ).2 a m, one_mul], ← sub_eq_zero, ← eq] at this
    simpa [e, pow_succ', mul_assoc] using this
  rw [← sub_eq_zero, ← zero_mul n, ← eq]
  exact Finset.sum_eq_zero fun β m => by simpa using zero β m

theorem rep_eq_one_of_trace (h : P.trace p 0 φ = P.trace p 0 1) : ∀ a ∈ P.finite p, a.rep φ = 1 := by
  have lt (a : Block (𝔔 p)) (ne : a.rep φ ≠ 1) : (a.traceOn (a.power + 1) 0 φ).re < (a.traceOn (a.power + 1) 0 1).re := by
    obtain ⟨n, pos, one⟩ := exists_forall_pow a.smooth
    simpa [Block.traceOn] using mul_lt_mul_of_pos_right (re_trace_lt pos ((map_pow ..).symm.trans (one φ)) ne) a.power.cast_add_one_pos
  refine fun a m => by_contra fun ne => ?_
  have := congrArg Complex.reAddGroupHom h
  simp only [trace, map_multiset_sum, Multiset.map_map] at this
  refine this.not_lt (Multiset.sum_lt_sum (fun b _ => ?_) ⟨a, m, lt a ne⟩)
  by_cases e : b.rep φ = 1
  · simp [Block.traceOn, e]
  · exact (lt b e).le

theorem IsBounded.power_eq_zero (h : P.IsBounded (1 / 2)) {Z : Multiset ℂ} (unit : ∀ z ∈ Z, ‖z‖ = 1)
    (eq : ∀ i, P.trace p i (φ ^ i) = (Z.map (· ^ i)).sum) : ∀ a ∈ P.finite p, a.power = 0 := fun a m => by
  obtain ⟨n, pos, one⟩ := exists_forall_pow (P.eventually_rep_eq_one p)
  have e : ((P.finite p).bind fun a => Fintype.card a.ι • (Multiset.range (a.power + 1)).map (a.scale · ^ n)) = Z.map (· ^ n) :=
    Character.Linear.eq_of_powerSums fun i => by
      simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_map, Function.comp_def,
        ← pow_mul', ← eq]
      refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
      rw [Block.traceOn, pow_mul φ, one _ a m, Matrix.trace_one, min_self, nsmul_eq_mul]; rfl
  obtain ⟨z, mem, k⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_bind.2 ⟨a, m, Multiset.mem_nsmul.2
    ⟨Fintype.card_ne_zero, Multiset.mem_map_of_mem _ (Multiset.self_mem_range_succ _)⟩⟩)
  by_contra ne
  have big : 1 < ‖a.scale a.power‖ := by
    rw [a.norm_scale]
    exact Real.one_lt_rpow (mod_cast p.2.one_lt) (by
      linarith [(abs_lt.1 (h.shift p a m)).2, (Nat.one_le_cast (α := ℝ)).2 (Nat.pos_of_ne_zero ne)])
  exact (one_lt_pow₀ big pos.ne').ne (by simpa [unit z mem] using congrArg norm k)

end FontaineMazurTheory.Local.Parameters.Parameter
