import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.MatrixSymmetricPowers

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Matrix Finset

variable {G : Type*} [Group G]

def HasMult (T ψ : G → ℂ) (m : ℂ) : Prop := ∃ I : (G → ℂ) →ₗ[ℂ] ℂ, I ψ = 1 ∧ ∀ σ, I (fun g => T (g * σ)) = m * ψ σ

theorem HasMult.entry {ι : Type} [Fintype ι] [DecidableEq ι] {π : G →* Matrix ι ι ℂ} {ψ : G →* ℂ} {m} (h : HasMult (fun σ => (π σ).trace) ψ m)
    {g v i} (e : π g = diagonal v) (inj : v.Injective) (hi : ψ g = v i) :
    ((∀ σ, π σ i i = ψ σ) → m = 1) ∧ (m ≠ 0 → (∀ σ, π σ i i = ψ σ) ∧ ∀ j ≠ i, ∀ σ τ, π σ i j * π τ j i = 0) := by
  obtain ⟨I, one, h⟩ := h
  let P : Matrix ι ι ℂ := .of fun a b => I fun σ => π σ a b
  let 𝓐 := Algebra.adjoin ℂ (MonoidHom.mrange (π.prod ψ) : Set (Matrix ι ι ℂ × ℂ))
  have mem (σ) : (π σ, ψ σ) ∈ 𝓐 := Algebra.subset_adjoin ⟨σ, rfl⟩
  have key {x} (hx : x ∈ 𝓐) : (P * x.1).trace = m * x.2 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => simp [mul_add, a, b]
    | smul c x _ a => simp [a, mul_left_comm]
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      refine .trans ?_ (h σ)
      rw [show (fun g => (π (g * σ)).trace) = ∑ a, ∑ b, π σ b a • fun g => π g a b by ext; simp [trace, Matrix.mul_apply, mul_comm]]
      simp [trace, Matrix.mul_apply, P, mul_comm]
  have proj (j) : (single j j 1, if j = i then 1 else 0) ∈ 𝓐 := by
    have l (a) : (Lagrange.basis univ v j).eval (v a) = if j = a then 1 else 0 := by
      split_ifs with h
      exacts [h ▸ Lagrange.eval_basis_self inj.injOn (mem_univ _), Lagrange.eval_basis_of_ne h (mem_univ _)]
    suffices (single j j 1, if j = i then 1 else 0) = aeval (π g, ψ g) (Lagrange.basis univ v j) from
      this ▸ Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem g)) (aeval_mem_adjoin_singleton ℂ _)
    rw [aeval_prod_apply, e, hi, coe_aeval_eq_eval, l, Prod.mk_left_inj]
    refine .trans ?_ (aeval_algHom_apply (diagonalAlgHom ℂ) v _).symm
    rw [← diagonal_single]
    exact congrArg diagonal (funext fun a => by simp [l, Pi.single_apply, eq_comm])
  have mid : P i i = m := by simpa [trace_mul_single] using key (proj i)
  refine ⟨fun e => by simpa [P, e, one] using mid.symm, fun m0 => ⟨fun σ => ?_, fun j ne σ τ => ?_⟩⟩
  · simpa [trace_mul_single, mid, m0] using key (mul_mem (mul_mem (proj i) (mem σ)) (proj i))
  · simpa [trace_mul_single, mid, m0, ne] using key (mul_mem (mul_mem (mul_mem (mul_mem (proj i) (mem σ)) (proj j)) (mem τ)) (proj i))

def Linked {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (A.trace ^ 2 - 4 * A.det) * (B.trace ^ 2 - 4 * B.det) = (2 * (A * B).trace - A.trace * B.trace) ^ 2

variable (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ)

theorem shapes : ((∃ σ, ρ σ 0 0 * ρ σ 1 0 ≠ 0) ∧ ∃ σ, ρ σ 0 0 * ρ σ 0 1 ≠ 0) ∨ ((∀ σ, ρ σ 1 0 = 0) ∨ ∀ σ, ρ σ 0 1 = 0) ∨
    (∃ σ, ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0) ∧ ∀ σ, ρ σ 1 0 = 0 ∧ ρ σ 0 1 = 0 ∨ ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0 := by
  have det (σ) := ((Group.isUnit σ).map (detMonoidHom.comp ρ)).ne_zero
  simp only [MonoidHom.comp_apply, coe_detMonoidHom, det_fin_two] at det
  refine or_iff_not_imp_left.2 fun h => or_iff_not_imp_left.2 fun t => ?_
  obtain ⟨⟨s, hs⟩, t, ht⟩ : (∃ s, ρ s 1 0 ≠ 0) ∧ ∃ s, ρ s 0 1 ≠ 0 := by simpa using t
  suffices ∀ σ, ρ σ 1 0 = 0 ∧ ρ σ 0 1 = 0 ∨ ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0 from ⟨⟨s, (this s).resolve_left fun h => hs h.1⟩, this⟩
  intro σ
  have := det σ
  simp only [not_and_or, not_exists, not_not] at h
  rcases h with h | h
  · have := And.intro (h (σ * s)) (And.intro (h σ) (h s))
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at this
    clear h det; grind
  · have := And.intro (h (t * σ)) (And.intro (h σ) (h t))
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at this
    clear h det; grind

structure HasPeriod (d : ℕ) : Prop where
  mult {n m} : HasMult (fun σ => (sym (2 * n) (ρ σ)).trace) (fun σ => (ρ σ).det ^ n) m → m = if d ∣ n then 1 else 0
  linked {σ τ} : d ≠ 0 → (ρ σ).trace ≠ 0 → (ρ τ).trace ≠ 0 → Linked (ρ σ) (ρ τ)

variable {ρ} {g : G} {α β : ℂ}

theorem period_of_diagonal (e : ρ g = diagonal ![α, β]) (ne : ∀ j > 0, α ^ j ≠ β ^ j) : ∃ d ≤ 2, HasPeriod ρ d := by
  have det (σ) : (ρ σ).det ≠ 0 := ((Group.isUnit σ).map (detMonoidHom.comp ρ)).ne_zero
  obtain ⟨a0, b0⟩ : α ≠ 0 ∧ β ≠ 0 := by simpa [e] using det g
  let i (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩
  have sub (n) : 2 * n - n = n := by omega
  have inj (n) : (monomials n ![α, β]).Injective := .of_lt_imp_ne fun a b l h => by
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b from l.le)
    change α ^ (n - a) * β ^ a.1 = α ^ (n - b) * β ^ b.1 at h
    rw [show n - a = n - b + j by omega] at h
    exact ne j (by omega) (mul_left_cancel₀ (a := α ^ (n - b) * β ^ a.1) (by simp [a0, b0]) (by rw [e] at h ⊢; linear_combination h))
  have key {n m} (h : HasMult (fun σ => (sym (2 * n) (ρ σ)).trace) (fun σ => (ρ σ).det ^ n) m) :
      ((∀ σ, sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n) → m = 1) ∧ (m ≠ 0 → (∀ σ, sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n) ∧
        ∀ j ≠ i n, ∀ σ τ, sym (2 * n) (ρ σ) (i n) j * sym (2 * n) (ρ τ) j (i n) = 0) :=
    HasMult.entry (π := (symHom _).comp ρ) (ψ := detMonoidHom.comp ρ ^ n) h (g := g) ((congrArg _ e).trans (sym_diagonal _)) (inj _)
      (by simp [e, monomials, i, sub, mul_pow])
  have tri {σ} (n) (h : ρ σ 1 0 = 0 ∨ ρ σ 0 1 = 0) : sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n := by
    rw [h.elim (fun h => (sym_of_upper h).2 (i n)) fun h => sym_of_lower h _]
    rcases h with h | h <;> simp [det_fin_two, h, i, sub, mul_pow]
  have anti {σ} (n) (h : ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0) : sym (2 * n) (ρ σ) (i n) (i n) = (-(ρ σ).det) ^ n := by
    simp only [sym, of_apply, i, sub, h.2, C_0, zero_mul, add_zero, ← C_pow, coeff_mul_C, coeff_top]
    simp [det_fin_two, h, mul_pow]
  have link {σ τ} (h : ρ σ 1 0 = 0 ∧ ρ τ 1 0 = 0 ∨ ρ σ 0 1 = 0 ∧ ρ τ 0 1 = 0) : Linked (ρ σ) (ρ τ) := by
    rcases h with h | h <;> simp [Linked, trace_fin_two, det_fin_two, Matrix.mul_apply, h] <;> ring
  rcases shapes ρ with ⟨⟨σ, hσ⟩, τ, hτ⟩ | t | ⟨⟨s, hs⟩, t⟩
  · refine ⟨0, by simp, fun {n m} h => ?_, by simp⟩
    split_ifs with z <;> rw [zero_dvd_iff] at z
    · subst z; exact (key h).1 (by simp [sym, i])
    by_contra m0
    have := ((key h).2 m0).2 0 (Fin.ne_of_val_ne (Ne.symm z)) σ τ
    rw [mul_ne_zero_iff] at hσ hτ
    simp [sym_first, sym_top, hσ, hτ, Nat.choose_eq_zero_iff, i] at this
    omega
  · exact ⟨1, by simp, fun h => by simpa using (key h).1 fun σ => tri _ (t.imp (· σ) (· σ)),
      fun _ _ _ => link (t.imp (fun h => ⟨h _, h _⟩) fun h => ⟨h _, h _⟩)⟩
  have diag {σ} (h : (ρ σ).trace ≠ 0) := ((t σ).resolve_right fun e => h (by simp [trace_fin_two, e])).1
  refine ⟨2, le_rfl, fun {n m} h => ?_, fun _ a b => link (.inl ⟨diag a, diag b⟩)⟩
  split_ifs with z <;> rw [← even_iff_two_dvd] at z
  · exact (key h).1 fun σ => (t σ).elim (fun h => tri n (.inl h.1)) fun h => (anti n h).trans (z.neg_pow _)
  by_contra m0
  have := ((key h).2 m0).1 s
  rw [anti n hs, (Nat.not_even_iff_odd.1 z).neg_pow, CharZero.neg_eq_self_iff] at this
  exact pow_ne_zero n (det s) this

theorem exists_period (t : (ρ g).trace = α + β) (d : (ρ g).det = α * β) (ne : ∀ j > 0, α ^ j ≠ β ^ j) : ∃ d ≤ 2, HasPeriod ρ d := by
  obtain ⟨P, e⟩ := exists_diagonal t d (by simpa using ne 1)
  let π : G →* Matrix (Fin 2) (Fin 2) ℂ := ⟨⟨fun σ => (P⁻¹).1 * ρ σ * P, by simp⟩, fun _ _ => by simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  have tr (σ) : (π σ).trace = (ρ σ).trace := trace_units_conj' ..
  have det (σ) : (π σ).det = (ρ σ).det := det_units_conj' ..
  have s (n σ) : (sym n (π σ)).trace = (sym n (ρ σ)).trace := by
    change (symHom n ((P⁻¹).1 * ρ σ * P.1)).trace = (symHom n (ρ σ)).trace
    rw [map_mul, trace_mul_comm, ← map_mul, Units.mul_inv_cancel_left]
  obtain ⟨d, l, m, k⟩ := period_of_diagonal (ρ := π) e ne
  simp only [Linked, ← map_mul, tr, det, s] at m k
  exact ⟨d, l, m, by simpa only [Linked, ← map_mul] using @k⟩

end GaussianFoundations.SlidingFunctions.Elliptic
