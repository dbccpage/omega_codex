import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.SmallGenerator
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.Defs

noncomputable section

open Set Size

namespace FontaineMazurTheory.DeRham.Algebraic.Stage

section

variable {A : Type} [CommRing A] {S : Set A} {γ x : A} {n g g' h m : ℕ}

variable (S γ n) in
def Reduced (g : ℕ) (x : A) : Prop := ∃ v : Fin n → A, (∀ i, v i ∈ smallPolyValues g S) ∧ ∑ i, v i * γ ^ i.1 = x

theorem Reduced.mono (le : g ≤ g') : Reduced S γ n g x → Reduced S γ n g' x
  | ⟨v, hv, eq⟩ => ⟨v, fun i => smallPolyValues_mono le le_rfl (hv i), eq⟩

theorem reduced_pow_of_lt {k : ℕ} (lt : k < n) : Reduced S γ n g (γ ^ k) :=
  ⟨fun i => if i = ⟨k, lt⟩ then 1 else 0,
    fun _ => ite_mem.2 ⟨fun _ => one_mem_smallPolyValues, fun _ => zero_mem_smallPolyValues⟩, by simp⟩

theorem reduced_sum {k : ℕ} {c x : Fin k → A} (le : k ≤ 2 ^ m) (hc : ∀ j, c j ∈ smallPolyValues g S)
    (hx : ∀ j, Reduced S γ n g' (x j)) : Reduced S γ n (m + (g + g')) (∑ j, c j * x j) := by
  choose v hv eq using hx
  refine ⟨fun i => ∑ j, c j * v j i, fun i => sum_mem_smallPolyValues_add (by simpa) fun j _ =>
    mul_mem_smallPolyValues_add (hc j) (hv j i), ?_⟩
  simp only [← eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Reduced.pow (top : Reduced S γ n h (γ ^ n)) (pos : 0 < n) (k : ℕ) : Reduced S γ n ((h + n) * k) (γ ^ k) := by
  induction k with
  | zero => exact reduced_pow_of_lt pos
  | succ k ih =>
    obtain ⟨v, hv, eq⟩ := ih
    rw [pow_succ, ← eq, Finset.sum_mul]
    simp only [mul_assoc, ← pow_succ]
    refine (reduced_sum (g' := h) n.lt_two_pow_self.le hv fun i => ?_).mono (by linarith)
    obtain lt | eq := (show i.1 + 1 ≤ n from i.2).lt_or_eq
    · exact reduced_pow_of_lt lt
    · rwa [eq]

theorem Reduced.of_mem (top : Reduced S γ n h (γ ^ n)) (pos : 0 < n) (hx : x ∈ smallPolyValues g (insert γ S)) :
    Reduced S γ n ((h + n + 2) * g) x := by
  obtain ⟨P, hP, rfl⟩ : x ∈ Polynomial.evalRingHom γ '' smallPolyValues g (insert .X (Polynomial.C '' S)) := by
    rw [image_smallPolyValues, image_insert_eq, image_image]; simpa
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_mem_smallPolyValues hP)),
    Finset.sum_range]
  exact (reduced_sum (k := g + 1) g.lt_two_pow_self (fun j => polynomial_coeff_mem_smallPolyValues hP j)
    fun j => (top.pow pos j).mono (Nat.mul_le_mul_left _ j.is_le)).mono (by linarith)

theorem trace_pow_mem {r j : ℕ} {M : Matrix (Fin r) (Fin r) A} (hM : ∀ i k, M i k ∈ smallPolyValues g S) (hj : 1 ≤ j) :
    (M ^ j).trace ∈ smallPolyValues ((g + r + r) * j) S := by
  have entries j : ∀ i k, (M ^ j) i k ∈ smallPolyValues ((g + r) * j) S := by
    induction j with
    | zero => exact fun _ _ => ite_mem.2 ⟨fun _ => one_mem_smallPolyValues, fun _ => zero_mem_smallPolyValues⟩
    | succ j ih =>
      exact fun i k => smallPolyValues_mono (by rw [Fintype.card_fin]; linarith) le_rfl
        (mul_apply_mem_smallPolyValues_add ih hM i k)
  exact smallPolyValues_mono (by rw [Finset.card_fin]; nlinarith) le_rfl
    (sum_mem_smallPolyValues_add_card fun i _ => entries j i i)

theorem dvd_trace_pow_sub {r : ℕ} {M N : Matrix (Fin r) (Fin r) A} (h : ∀ i k, x ∣ M i k - N i k) (j : ℕ) :
    x ∣ (M ^ j).trace - (N ^ j).trace := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, AddMonoidHom.map_trace, Matrix.map_pow] at h ⊢
  congr 2
  exact Matrix.ext h

end

variable {ℓ d s : ℕ} [Fact ℓ.Prime] {t : Fin (d + 1) → ℤ_[ℓ]} {σ : GrowthScale} {γ : ℤ_[ℓ]}

theorem exists_freeOrder (independent : AlgebraicIndependent ℤ t) (card : d + 1 ≤ σ s)
    (hγ : γ ∈ smallRoots (σ s) (range t)) (growth : IntegralGrowth (σ s) (σ s) t γ) :
    ∃ O : FreeOrder ℓ d, (∀ P, O.θ P = MvPolynomial.aeval t P) ∧ Fintype.card O.ι ≤ σ s ∧
      (∀ i, O.e i ∈ smallPolyValues (σ s) (insert γ (range t))) ∧
      ∀ {g H x}, x ∈ smallPolyValues g (insert γ (range t)) → σ (s + 7) * g ≤ H → O.order.Holds x H H := by
  obtain ⟨n, pos, le, free, top : Reduced _ _ _ _ _⟩ := exists_equation independent (by simpa) hγ growth
  have lift {g x} : Reduced (range t) γ n g x → ∃ v : Fin n → Poly d,
      ∑ i, MvPolynomial.aeval t (v i) * γ ^ i.1 = x ∧ ∀ i, Traces.Size.Bounded (v i) g g := by
    rintro ⟨v, hv, rfl⟩
    choose P size eq using fun i => mem_smallPolyValues_range.1 (hv i)
    exact ⟨P, by simp only [eq], fun i => bounded_of_size (size i)⟩
  refine ⟨{ ι := Fin n, one := ⟨0, pos⟩, θ := (MvPolynomial.aeval t).toRingHom, e i := γ ^ i.1, e_one := pow_zero _
            independent := free, exists_mul i j := (lift (top.pow pos (i + j))).imp fun _ h => h.1.trans (pow_add ..) },
    fun _ => rfl, (Fintype.card_fin n).trans_le le, fun (i : Fin n) => ?_, fun hx bound => ?_⟩
  · exact smallPolyValues_mono (by omega) le_rfl
      (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl (mem_insert _ _)) i)
  · exact lift ((top.of_mem pos hx).mono ((Nat.mul_le_mul_right _ (by small)).trans bound))

end FontaineMazurTheory.DeRham.Algebraic.Stage
