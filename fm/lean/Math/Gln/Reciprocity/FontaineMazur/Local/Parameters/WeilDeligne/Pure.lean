import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Defs
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Deligne
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Module Module.End Matrix FontaineMazurTheory.Local.Monodromy
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters.WeilDeligne

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

theorem finrank_eq_add {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (S : Submodule k V) (g : End k V) :
    finrank k S = finrank k (S.map g) + finrank k (S ⊓ LinearMap.ker g : Submodule k V) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact (g.domRestrict S).finrank_range_add_finrank_ker.symm

theorem map_sub_of_injective {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (inj : Function.Injective f) (s t : Multiset α) :
    (s - t).map f = s.map f - t.map f := Quotient.inductionOn₂ s t fun _ _ => by simp [List.map_diff inj]

structure HasWeights (Φ N : Matrix n n k) (Q w : ℕ) : Prop where
  two_le : 2 ≤ Q
  down : ∀ i : ℕ, Shifts Φ (N ^ i) ((Q : k) ^ (-i : ℤ))
  up : ∀ i : ℕ, Shifts Φᵀ (Nᵀ ^ i) ((Q : k) ^ (i : ℤ))
  exists_hasWeight : ∀ {α}, Φ.charpoly.IsRoot α → ∃ m, HasWeight Q m α
  upper : ∀ {α : k} {v} {i : ℕ}, v ≠ 0 → Φ *ᵥ v = α • v → N ^ i *ᵥ v = 0 → ∀ e : k →+* ℂ, ‖e α‖ ^ 2 ≤ (Q : ℝ) ^ (w + i - 1 : ℤ)
  lower : ∀ {α : k} {v} {i : ℕ}, v ≠ 0 → Φᵀ *ᵥ v = α • v → Nᵀ ^ i *ᵥ v = 0 → ∀ e : k →+* ℂ, (Q : ℝ) ^ (w - i + 1 : ℤ) ≤ ‖e α‖ ^ 2

theorem HasWeights.ne_zero {Φ N : Matrix n n k} {Q w : ℕ} (h : HasWeights Φ N Q w) : Q ≠ 0 := by have := h.two_le; omega

variable [CharZero k]

theorem HasWeights.of_twist {Φ N : Matrix n n k} {Q w M : ℕ} (h : HasBounds ((Q : k) ^ M • Φ) N Q (w + 2 * M)) : HasWeights Φ N Q w := by
  have ne : (Q : k) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 h.ne_zero)
  have Q0 : (0 : ℝ) < Q := mod_cast h.ne_zero.bot_lt
  have shifts {A B : Matrix n n k} {c : k} (s : Shifts ((Q : k) ^ M • A) B c) : Shifts A B c := by
    rwa [Shifts, smul_mul_assoc, mul_smul_comm, smul_comm c, smul_right_inj ne] at s
  have eigen {A : Matrix n n k} {α : k} {v} (e : A *ᵥ v = α • v) : ((Q : k) ^ M • A) *ᵥ v = ((Q : k) ^ (M : ℤ) * α) • v := by
    rw [smul_mulVec, e, smul_smul, zpow_natCast]
  refine ⟨h.two_le, fun i => shifts (h.down i), fun i => shifts (h.up i), fun {α} root => ?_,
    fun {α v i} v0 eq zero e => ?_, fun {α v i} v0 eq zero e => ?_⟩
  · obtain ⟨-, m, wt⟩ := h.exists_hasWeight (isRoot_iff.2 ((isRoot_iff.1 root).imp fun _ a => a.imp_right eigen))
    have := wt.shift h.ne_zero (-M) rfl
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel_left₀ ne] at this
    exact ⟨_, this⟩
  · rw [← mul_le_mul_iff_right₀ (zpow_pos Q0 (2 * M)), ← norm_zpow_mul h.ne_zero, ← zpow_add₀ Q0.ne']
    exact (h.upper v0 (eigen eq) zero e).trans_eq (congrArg _ (by omega))
  · rw [← mul_le_mul_iff_right₀ (zpow_pos Q0 (2 * M)), ← norm_zpow_mul h.ne_zero, ← zpow_add₀ Q0.ne']
    exact (h.lower v0 (eigen eq) zero e).trans_eq' (congrArg _ (by omega))

section

variable {Φ N : Matrix n n k} {Q w i : ℕ} {α : k} {m : ℤ} (h : HasWeights Φ N Q w)
include h

theorem keeps (i : ℕ) : ∀ v ∈ LinearMap.ker (N ^ i).mulVecLin, Φ.mulVecLin v ∈ LinearMap.ker (N ^ i).mulVecLin := fun v e => by
  have := (h.down i).mulVecLin.apply v
  rw [LinearMap.mem_ker.1 e, map_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ (Nat.cast_ne_zero.2 h.ne_zero))

variable [IsAlgClosed k] (σ : k →+* ℂ)
include σ

theorem finrank_map_of_le (wt : HasWeight Q m α) (le : w + i ≤ m) :
    finrank k ((maxGenEigenspace Φ.mulVecLin α).map (N ^ i).mulVecLin) = Φ.charpoly.rootMultiplicity α :=
  ((h.down i).mulVecLin.finrank_map (zpow_ne_zero _ (Nat.cast_ne_zero.2 h.ne_zero)) fun v ne e zero => by
    have := h.upper ne e zero σ
    rw [wt σ, zpow_le_zpow_iff_right₀ (mod_cast h.two_le)] at this
    omega).trans finrank_eq

theorem rootMultiplicity_le (wt : HasWeight Q (w + m) α) : Φ.charpoly.rootMultiplicity α ≤ Φ.charpoly.rootMultiplicity (Q ^ (-m) * α) := by
  obtain ⟨i, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [← finrank_map_of_le h σ wt le_rfl, ← finrank_eq]
    exact Submodule.finrank_mono ((h.down i).mulVecLin.map_le α)
  rw [← charpoly_transpose, ← finrank_eq, ← finrank_eq, neg_neg,
    ← (h.up i).mulVecLin.finrank_map (α := α) (zpow_ne_zero _ (Nat.cast_ne_zero.2 h.ne_zero))]
  · exact Submodule.finrank_mono ((h.up i).mulVecLin.map_le α)
  intro v ne e zero
  have := h.lower ne e zero σ
  rw [wt σ, zpow_le_zpow_iff_right₀ (mod_cast h.two_le)] at this
  omega

theorem finrank_inf_ker (i : ℕ) (α : k) : finrank k (maxGenEigenspace Φ.mulVecLin α ⊓ LinearMap.ker (N ^ i).mulVecLin : Submodule k _) =
    Φ.charpoly.rootMultiplicity α - Φ.charpoly.rootMultiplicity (Q ^ (-i : ℤ) * α) := by
  have Q0 : (Q : k) ≠ 0 := Nat.cast_ne_zero.2 h.ne_zero
  have sum := finrank_eq_add (maxGenEigenspace Φ.mulVecLin α) (N ^ i).mulVecLin
  have le := Submodule.finrank_mono ((h.down i).mulVecLin.map_le α)
  rw [finrank_eq] at sum le
  by_cases root : Φ.charpoly.IsRoot α
  swap; · have := Polynomial.rootMultiplicity_eq_zero root; omega
  obtain ⟨m, wt⟩ := h.exists_hasWeight root
  rcases le_total (w + i : ℤ) m with high | low
  · have := finrank_map_of_le h σ wt high; omega
  obtain ⟨d, e⟩ := Int.le.dest low
  have a := rootMultiplicity_le h σ (m := -(i + d)) (wt.shift h.ne_zero (-i) (by omega))
  rw [← mul_assoc, ← zpow_add₀ Q0, show (- -(i + d) + -i : ℤ) = d by ring,
    ← finrank_map_of_le h σ (i := i + d) (wt.shift h.ne_zero d rfl) (by omega), pow_add, mulVecLin_mul, Submodule.map_comp] at a
  have b := (h.down d).mulVecLin.map_le (Q ^ (d : ℤ) * α)
  rw [← mul_assoc, ← zpow_add₀ Q0, neg_add_cancel, zpow_zero, one_mul] at b
  have := a.trans (Submodule.finrank_mono (Submodule.map_mono b))
  omega

theorem trace_restrict [DecidableEq k] (i : ℕ) :
    LinearMap.trace _ _ (Φ.mulVecLin.restrict (keeps h i)) = (Φ.charpoly.roots - Φ.charpoly.roots.map ((Q : k) ^ i * ·)).sum := by
  have ne : (Q : k) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 h.ne_zero)
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine congrArg _ (Multiset.ext' fun α => ?_)
  have := Multiset.count_map_eq_count' _ Φ.charpoly.roots (mul_right_injective₀ ne) (Q ^ (-i : ℤ) * α)
  rw [show (Q : k) ^ i * (Q ^ (-i : ℤ) * α) = α by simp [ne]] at this
  rw [Multiset.count_sub, this, Polynomial.count_roots, Polynomial.count_roots, Polynomial.count_roots, ← finrank_inf_ker h σ,
    ← LinearMap.finrank_maxGenEigenspace_eq, ← Submodule.finrank_map_subtype_eq, inf_comm, Submodule.inf_genEigenspace _ _ (keeps h i)]

end

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} (W : WeilDeligne 𝔓 k n) (σ : k →+* ℂ)
  (w : ℕ) {j : ℕ} {φ : 𝔓.group}

theorem sqrt_ne_zero (p : Nat.Primes) : ((√(p : ℕ) : ℝ) : ℂ) ≠ 0 := by simpa using p.2.ne_zero

omit [CharZero k] in
theorem scale_injective (p : Nat.Primes) (m : ℕ) : Function.Injective fun α => σ α / ((√(p : ℕ) : ℝ) : ℂ) ^ m :=
  fun _ _ e => σ.injective ((div_left_inj' (pow_ne_zero _ (sqrt_ne_zero p))).1 e)

theorem isWeilFunction : IsWeilFunction (normalise σ w W.trace) where
  comm {i j φ ψ} _ a b := by simp only [normalise, trace]; rw [W.act_mul a b, add_comm i j, W.act_mul b a, trace_mul_comm]
  smooth := W.smooth.mono fun ι h zero j φ pos deg => by
    obtain ⟨X, comm, e⟩ := h zero
    have : (W.act j φ * (X * W.N)).trace = 0 := by
      refine eq_zero_of_mul_eq_self_left (b := ((p : ℕ) : k) ^ j) (mod_cast (Nat.one_lt_pow pos.ne' p.2.one_lt).ne') ?_
      conv_rhs => rw [← mul_assoc, trace_mul_cycle, W.shifts pos deg, smul_mul_assoc, trace_smul, mul_assoc, ← comm.eq]
      rfl
    simp only [normalise, trace, show W.act j _ = _ from W.act_mul deg zero, e, mul_add, mul_one, trace_add, this, add_zero]

def eigenvalues (j : ℕ) (φ : 𝔓.group) : Multiset ℂ := (W.act j φ).charpoly.roots.map fun α => σ α / ((√(p : ℕ) : ℝ) : ℂ) ^ (j * w)

variable [IsAlgClosed k]

omit [CharZero k] in
theorem powerSum_roots (A : Matrix n n k) (c : ℂ) (m : ℕ) :
    ((A.charpoly.roots.map fun α => σ α / c).map (· ^ m)).sum = σ (A ^ m).trace / c ^ m := by
  simp [Character.Linear.trace_pow, map_multiset_sum, div_pow, Multiset.sum_map_div]

omit [CharZero k] in
theorem hasEigenvalues (deg : HasDegree j φ) : HasEigenvalues (normalise σ w W.trace) (Fintype.card n) j φ (W.eigenvalues σ w j φ) where
  card_eq := by simp [eigenvalues, IsAlgClosed.card_roots_eq_natDegree]
  pow_eq m pos := by
    have : W.act (j * m) (φ ^ m) = W.act j φ ^ m := by
      induction m, pos using Nat.le_induction with
      | base => simp
      | succ m _ ih => rw [mul_add_one, pow_succ, W.act_mul (deg.pow m) deg, ih, pow_succ]
    rw [eigenvalues, powerSum_roots, normalise, trace, this, ← pow_mul, mul_right_comm]

variable {W w}

theorem isTemperedCharacter (pure : ∀ j φ, 0 < j → HasDegree j φ → HasWeights (W.act j φ) W.N ((p : ℕ) ^ j) w) :
    IsTemperedCharacter (normalise σ w W.trace) (Fintype.card n) := by
  classical
  refine ⟨W.isWeilFunction σ w, fun {j φ} pos deg => ⟨_, W.hasEigenvalues σ w deg, ?_⟩⟩
  have h := pure j φ pos deg
  have Q0 : (0 : ℝ) < ((p : ℕ) ^ j : ℕ) := mod_cast h.ne_zero.bot_lt
  have sq : (√(p : ℕ) ^ j) ^ 2 = (((p : ℕ) ^ j : ℕ) : ℝ) := by rw [pow_right_comm]; simp
  have key β (mem : β ∈ W.eigenvalues σ w j φ) : (∃ m : ℤ, ‖β‖ = (√(p : ℕ) ^ j) ^ m) ∧
      (W.eigenvalues σ w j φ).count β ≤ (W.eigenvalues σ w j φ).count (conj β)⁻¹ := by
    obtain ⟨α, root, e⟩ := Multiset.mem_map.1 mem
    obtain ⟨m, wt⟩ := h.exists_hasWeight (Polynomial.isRoot_of_mem_roots root)
    obtain ⟨m, rfl⟩ : ∃ m' : ℤ, m = w + m' := ⟨m - w, by ring⟩
    have norm : ‖β‖ ^ 2 = (((p : ℕ) ^ j : ℕ) : ℝ) ^ m := by
      rw [← e, norm_div, div_pow, wt σ, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), pow_mul, pow_right_comm _ w, sq,
        zpow_add₀ Q0.ne', zpow_natCast, mul_div_cancel_left₀ _ (pow_pos Q0 w).ne']
    refine ⟨⟨m, (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [norm, ← sq, pow_two, pow_two, mul_zpow])⟩, ?_⟩
    have : (conj β)⁻¹ = σ ((((p : ℕ) ^ j : ℕ) : k) ^ (-m) * α) / ((√(p : ℕ) : ℝ) : ℂ) ^ (j * w) := by
      rw [map_mul, mul_div_assoc, e, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, ← Complex.sq_norm, norm, mul_comm]; simp
    rw [this, ← e]
    simp only [eigenvalues, Multiset.count_map_eq_count' _ _ (scale_injective σ p _), Polynomial.count_roots]
    exact rootMultiplicity_le h σ wt
  refine ⟨(Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun β => ?_) (by simp)).symm, fun β m => (key β m).1⟩
  have inv : Function.Involutive fun β : ℂ => (conj β)⁻¹ := fun _ => by simp
  conv_rhs => rw [← inv β, Multiset.count_map_eq_count' _ _ inv.injective]
  by_cases m : β ∈ W.eigenvalues σ w j φ
  exacts [(key β m).2, by simp [m]]

theorem sum_sub_eigenvalues [DecidableEq ℂ] (h : HasWeights (W.act j φ) W.N ((p : ℕ) ^ j) w) (i : ℕ) :
    (W.eigenvalues σ w j φ - (W.eigenvalues σ w j φ).map (((p : ℕ) : ℂ) ^ (j * i) * ·)).sum =
      σ (LinearMap.trace _ _ ((W.act j φ).mulVecLin.restrict (keeps h i))) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  classical
  rw [trace_restrict h σ, map_multiset_sum, ← Multiset.sum_map_div, map_sub_of_injective (scale_injective σ p _)]
  simp [eigenvalues, mul_div_assoc, pow_mul]

end FontaineMazurTheory.Local.Parameters.WeilDeligne
