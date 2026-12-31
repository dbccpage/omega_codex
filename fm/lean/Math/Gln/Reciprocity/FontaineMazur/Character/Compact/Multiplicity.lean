import Gln.Reciprocity.FontaineMazur.Character.Compact.SchurRelations
import Gln.Reciprocity.FontaineMazur.Character.Compact.Neat

noncomputable section

open MeasureTheory Matrix

namespace FontaineMazurTheory.Character.Compact

variable {K n d : Type} [Group K] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] {S : Subgroup K} {τ χ : K → ℂ}

abbrev extend (ρ : K →* Matrix n n ℂ) : MonoidAlgebra ℂ K →ₐ[ℂ] Matrix n n ℂ := MonoidAlgebra.lift ℂ _ K ρ

theorem exists_coefficient {U : S →* Matrix n n ℂ} (zero : ∀ k ∉ S, τ k = 0) (eq : ∀ k : S, τ k = (U k).trace)
    (mem : χ ∈ translates τ) : ∃ A : Matrix n n ℂ, ∀ k : S, χ k = (A * U k).trace := by
  induction mem using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨g, rfl⟩ := m
    by_cases hg : g ∈ S
    · exact ⟨U ⟨g, hg⟩, fun k => by simpa using eq (⟨g, hg⟩ * k)⟩
    · exact ⟨0, fun k => by simpa using zero _ ((S.mul_mem_cancel_right k.2).not.2 hg)⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b; exact ⟨A + B, fun k => by simp [a, b, add_mul]⟩
  | smul c _ _ a => obtain ⟨A, a⟩ := a; exact ⟨c • A, fun k => by simp [a]⟩

variable {ρ : K →* Matrix d d ℂ}

theorem extend_congr {U : K →* Matrix n n ℂ} (span : Submodule.span ℂ (Set.range ρ) = ⊤) {A : Matrix n n ℂ}
    (h : ∀ k, (ρ k).trace = (A * U k).trace) {a b : MonoidAlgebra ℂ K} (eq : extend U a = extend U b) :
    extend ρ a = extend ρ b := by
  have all a : (extend ρ a).trace = (A * extend U a).trace := by
    induction a using MonoidAlgebra.induction_on <;> simp [mul_add, *]
  have : traceLinearMap d ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (extend ρ a) = traceLinearMap d ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (extend ρ b) :=
    LinearMap.ext_on_range span fun k => by
      have : (extend ρ (a * .of ℂ K k)).trace = (extend ρ (b * .of ℂ K k)).trace := by rw [all, all, map_mul, map_mul, eq]
      simpa using this
  exact ext_iff_trace_mul_right.2 (LinearMap.congr_fun this)

theorem trace_of_compress {Q M : Matrix d d ℂ} {c : ℂ} (idem : Q * Q = Q) (h : Q * M * Q = c • Q) :
    (Q * M).trace = c * Q.trace := by
  simpa [trace_mul_cycle Q M Q, idem] using congrArg trace h

theorem trace_le_one (span : Submodule.span ℂ (Set.range ρ) = ⊤) {Q : Matrix d d ℂ} {φ : K → ℂ} (idem : Q * Q = Q)
    (h : ∀ k, Q * ρ k * Q = φ k • Q) : Q.trace.re ≤ 1 := by
  have all : Q.trace • LinearMap.mulLeftRight ℂ (Q, Q) = (traceLinearMap d ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ Q).smulRight Q :=
    LinearMap.ext_on_range span fun k => by simp [trace_of_compress idem (h k), h, smul_smul, mul_comm]
  have entry i j : Q.trace * (Q i i * Q j j) = Q i j * Q j i := by
    have := congrFun₂ (LinearMap.congr_fun all (single i j 1)) i j
    simp [trace_mul_single] at this
    simpa [mul_apply, single_apply, ite_and, mul_comm (Q j i)] using this
  have cube : Q.trace * (Q.trace * Q.trace) = (Q * Q).trace := by
    conv_lhs => rhs; rw [trace, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, diag_apply, entry]; rfl
  rw [idem, mul_right_eq_self₀, mul_self_eq_one_iff] at cube
  obtain (h | h) | h := cube <;> simp [h]

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem exists_multiplicity (hS : IsOpen (S : Set K)) (h : IsTrace S τ) (hτ : Continuous τ) (ne : τ 1 ≠ 0) {r : ℕ} (hr : 0 < r)
    (dense : Dense {k : S | ∃ Z : Multiset ℂ, IsNeat Z ∧ ∀ i : ℕ, τ (k.1 ^ i) = r * (Z.map (· ^ i)).sum}) :
    ∃ χ, IsIrreducibleTrace S χ ∧ Continuous χ ∧ r ≤ (S.index * dot μ τ χ).re := by
  have := compactSpace hS
  obtain ⟨ν, _, _, -⟩ := exists_measure μ hS
  obtain ⟨n, U, hU, inv, eq⟩ := exists_unitary hS h hτ
  have : NeZero n := ⟨by simpa using (eq 1).symm.trans_ne ne⟩
  obtain ⟨a, P, ha, idem, rank, compress⟩ := exists_minimal hU
    (fun k => mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, ← inv, ← map_mul])) hr
    (by simpa only [← map_pow, ← eq, Subgroup.coe_pow] using dense)
  choose φ hφ using compress
  obtain ⟨N, χ, hχ, sum⟩ := h.exists_eq_sum
  have cont i := (hχ i).2.continuous hτ
  choose d pos ρ hρ span trace using fun i => exists_continuous_irreducible (hχ i).1 (cont i)
  have total a : (extend U a).trace = ∑ i, (extend (ρ i) a).trace := by
    induction a using MonoidAlgebra.induction_on with
    | of k => simp [← eq, ← trace, sum]
    | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
    | smul c a ha => simp [ha, Finset.mul_sum]
  have each i : (extend (ρ i) a).trace.re ≤ 1 ∧
      ((extend (ρ i) a).trace ≠ 0 → ∀ k : S, χ i k = d i * ∫ x, φ (x * k * x⁻¹) ∂ν) := by
    obtain ⟨A, hA⟩ := exists_coefficient h.zero eq (hχ i).2.mem_translates
    simp only [trace] at hA
    have idem' := extend_congr (span i) hA (a := a * a) (b := a) (by simp [ha, idem])
    have hφ' k := extend_congr (span i) hA (a := a * .of ℂ S k * a) (b := φ k • a) (by simp [ha, hφ])
    simp only [map_mul, map_smul, MonoidAlgebra.lift_of] at idem' hφ'
    refine ⟨trace_le_one (span i) idem' hφ', fun ne k => mul_left_cancel₀ ne ?_⟩
    rw [trace, ← schur ν (hρ i) (span i)]
    simp only [← map_mul (ρ i), trace_of_compress idem' (hφ' _), integral_mul_const, Fintype.card_fin]; ring
  rw [← ha, total] at rank
  obtain ⟨i, hi⟩ : ∃ i, (extend (ρ i) a).trace ≠ 0 := by
    by_contra! zero
    simp [zero, hr.ne'] at rank
  refine ⟨χ i, (hχ i).1, cont i, rank.trans ?_⟩
  rw [sum, dot_sum_left cont (cont i), Finset.mul_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨m, hm⟩ := exists_dot_eq μ hS (hχ j).1.isTrace (cont j) (hχ i).1.isTrace (cont i)
  rw [hm]
  by_cases hj : (extend (ρ j) a).trace = 0
  · simp [hj]
  have : χ j = (d j / d i : ℂ) • χ i := funext fun k => by
    by_cases hk : k ∈ S
    · simp [(each i).2 hi ⟨k, hk⟩, (each j).2 hj ⟨k, hk⟩, ← mul_assoc, (pos i).ne']
    · simp [(hχ _).1.zero k hk]
  rw [this, dot_smul_left, mul_left_comm, dot_irreducible μ hS (hχ i).1 (cont i)] at hm
  refine (each j).1.trans (Nat.one_le_cast.2 (Nat.pos_of_ne_zero ?_))
  rintro rfl
  simp [(pos i).ne', (pos j).ne'] at hm

end FontaineMazurTheory.Character.Compact
