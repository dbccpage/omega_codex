import Mathlib

noncomputable section
namespace SteinbergForms.Sheets.Lines
open Polynomial Finset Filter

variable {R R' : Type} [CommRing R] [CommRing R'] (x y : ℕ → R) (φ : R →+* R') {n m d : ℕ} {a b : ℕ × ℕ}

def newtonBasisPolynomial₂ (n : ℕ) : R[X] := ∏ b ∈ range n, (X - C (x b))

theorem monic_newtonBasis (n) : (newtonBasisPolynomial₂ x n).Monic := monic_prod_X_sub_C ..
@[simp] theorem newtonBasis_zero : newtonBasisPolynomial₂ x 0 = 1 := rfl
theorem newtonBasis_succ (n) : newtonBasisPolynomial₂ x (n + 1) = newtonBasisPolynomial₂ x n * (X - C (x n)) := prod_range_succ ..
theorem newtonBasis_add (n m) : newtonBasisPolynomial₂ x (n + m) = newtonBasisPolynomial₂ x n * newtonBasisPolynomial₂ (fun b => x (n + b)) m := prod_range_add ..
theorem newtonBasis_dvd_of_le (l : n ≤ m) : newtonBasisPolynomial₂ x n ∣ newtonBasisPolynomial₂ x m := prod_dvd_prod_of_subset _ _ _ (range_mono l)
theorem map_newtonBasis (n) : (newtonBasisPolynomial₂ x n).map φ = newtonBasisPolynomial₂ (φ ∘ x) n := by simp [newtonBasisPolynomial₂, Polynomial.map_prod]

variable {x} in
theorem newtonBasis_mul_add_of_periodic (p : x.Periodic d) (q n) : newtonBasisPolynomial₂ x (d * q + n) = newtonBasisPolynomial₂ x d ^ q * newtonBasisPolynomial₂ x n := by
  induction q with
  | zero => simp
  | succ q h => rw [show d * (q + 1) + n = d + (d * q + n) by ring, newtonBasis_add]; simp only [add_comm d, p _, h]; ring

def diff (n : ℕ) : R[X] →ₗ[R] R :=
  ⟨⟨fun f => (f /ₘ newtonBasisPolynomial₂ x n).eval (x n), by simp [add_divByMonic]⟩, by simp [smul_divByMonic]⟩

theorem diff_mul (n f) : diff x n (newtonBasisPolynomial₂ x n * f) = f.eval (x n) := by simp [diff, mul_divByMonic_cancel_left _ (monic_newtonBasis x n)]

theorem diff_of_dvd {f} (l : n < m) (h : newtonBasisPolynomial₂ x m ∣ f) : diff x n f = 0 := by
  obtain ⟨g, rfl⟩ := (newtonBasis_dvd_of_le x l).trans h
  simp [newtonBasis_succ, mul_assoc, diff_mul]

theorem diff_of_lt (l : m < n) : diff x n (newtonBasisPolynomial₂ y m) = 0 := by
  nontriviality R
  have : newtonBasisPolynomial₂ y m /ₘ newtonBasisPolynomial₂ x n = 0 := (divByMonic_eq_zero_iff (monic_newtonBasis ..)).2 (degree_lt_degree (by simpa [newtonBasisPolynomial₂]))
  simp [diff, this]

theorem dividedDifference_newtonBasis (n m) : diff x n (newtonBasisPolynomial₂ x m) = if n = m then 1 else 0 := by
  obtain l | rfl | l := lt_trichotomy n m
  · simp [diff_of_dvd x l dvd_rfl, l.ne]
  · simpa using diff_mul x n 1
  · simp [diff_of_lt x x l, l.ne']

theorem map_diff (n f) : φ (diff x n f) = diff (φ ∘ x) n (f.map φ) := by
  simp [diff, ← map_newtonBasis, ← map_divByMonic φ (monic_newtonBasis x n)]

def base (a : ℕ × ℕ) : R[X][X] := C (newtonBasisPolynomial₂ x a.1) * (newtonBasisPolynomial₂ x a.2).map C
def coord (a : ℕ × ℕ) : R[X][X] →ₗ[R] R := diff x a.1 ∘ₗ (diff (C ∘ x) a.2).restrictScalars R

theorem coord_base_eq (a b) : coord x a (base y b) = diff x a.1 (newtonBasisPolynomial₂ y b.1) * diff x a.2 (newtonBasisPolynomial₂ y b.2) := by
  rw [coord, base, LinearMap.comp_apply, LinearMap.restrictScalars_apply, C_mul', map_smul, ← map_diff, smul_eq_mul, mul_comm, C_mul', map_smul,
    smul_eq_mul, mul_comm]

@[simp] theorem coord_base (a b) : coord x a (base x b) = if a = b then 1 else 0 := by
  simp only [coord_base_eq, dividedDifference_newtonBasis, Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]

theorem coord_of_not_le (h : ¬a ≤ b) : coord x a (base y b) = 0 := by
  obtain l | l := not_and_or.1 h <;> simp [coord_base_eq, diff_of_lt x y (not_le.1 l)]

theorem coord_of_mem {f} (l : a.1 < n) (l' : a.2 < m) (h : f ∈ Ideal.span {C (newtonBasisPolynomial₂ x n)} ⊔ .span {(newtonBasisPolynomial₂ x m).map C}) : coord x a f = 0 := by
  obtain ⟨_, p, g, q, rfl⟩ := Submodule.mem_sup.1 h
  rw [Ideal.mem_span_singleton] at p q
  obtain ⟨f, rfl⟩ := p
  simp [coord, diff_of_dvd _ l' (map_newtonBasis x C m ▸ q), C_mul', diff_of_dvd x l (dvd_mul_right ..)]

theorem map_base (a) : (base x a).map (mapRingHom φ) = base (φ ∘ x) a := by simp [base, map_newtonBasis, Function.comp_def]
theorem map_coord (a f) : φ (coord x a f) = coord (φ ∘ x) a (f.map (mapRingHom φ)) := by
  have := map_diff (C ∘ x) (mapRingHom φ) a.2 f
  simp only [coe_mapRingHom, Function.comp_def, map_C] at this
  simp [coord, map_diff, Function.comp_def, this]

theorem inner_mul_base (a) : C X * base x a = base x (a.1 + 1, a.2) + x a.1 • base x a := by simp [base, newtonBasis_succ, Algebra.smul_def]; ring
theorem outer_mul_base (a) : X * base x a = base x (a.1, a.2 + 1) + x a.2 • base x a := by simp [base, newtonBasis_succ, Algebra.smul_def]; ring

theorem forall_mem {V : Submodule R R[X][X]} (o : 1 ∈ V) (a : ∀ f ∈ V, C X * f ∈ V) (b : ∀ f ∈ V, X * f ∈ V) (f) : f ∈ V := by
  induction f using Polynomial.induction_on with
  | add _ _ a b => exact V.add_mem a b
  | monomial n r h => rw [pow_succ', mul_left_comm]; exact b _ h
  | C f =>
    induction f using Polynomial.induction_on with
    | add _ _ a b => rw [C_add]; exact V.add_mem a b
    | monomial n r h => rw [pow_succ', mul_left_comm, C_mul]; exact a _ h
    | C r => have := V.smul_mem r o; rwa [← C_1, ← C_1, smul_C, smul_C, smul_eq_mul, mul_one] at this

theorem span_base : Submodule.span R (Set.range (base x)) = ⊤ := by
  have m (a) : base x a ∈ Submodule.span R (Set.range (base x)) := Submodule.subset_span ⟨a, rfl⟩
  have k {E : Type} [CommRing E] [Algebra R E] {g} {B : ℕ × ℕ → E} (h : ∀ a, g * B a ∈ Submodule.span R (Set.range B)) :
      ∀ f ∈ Submodule.span R (Set.range B), g * f ∈ Submodule.span R (Set.range B) := fun _ v =>
    (Submodule.span_le (p := .comap (LinearMap.mulLeft R g) (.span R (Set.range B)))).2 (Set.range_subset_iff.2 h) v
  refine Submodule.eq_top_iff'.2 (forall_mem (by simpa [base] using m 0) (k fun a => ?_) (k fun a => ?_))
  · rw [inner_mul_base]; exact add_mem (m _) (Submodule.smul_mem _ _ (m _))
  · rw [outer_mul_base]; exact add_mem (m _) (Submodule.smul_mem _ _ (m _))

theorem ext_base {M : Type} [AddCommGroup M] [Module R M] {f g : R[X][X] →ₗ[R] M} (h : ∀ a, f (base x a) = g (base x a)) : f = g :=
  LinearMap.ext_on_range (span_base x) h

def proj (Δ : Finset (ℕ × ℕ)) : Module.End R R[X][X] := ∑ a ∈ Δ, (coord x a).smulRight (base x a)

theorem proj_apply (Δ f) : proj x Δ f = ∑ a ∈ Δ, coord x a f • base x a := by simp [proj]
theorem proj_base (Δ a) : proj x Δ (base x a) = if a ∈ Δ then base x a else 0 := by simp [proj]
theorem coord_proj (Δ a f) : coord x a (proj x Δ f) = if a ∈ Δ then coord x a f else 0 := by simp [proj]

theorem eventually_proj (f) : ∀ᶠ Δ in atTop, proj x Δ f = f := by
  induction (Submodule.eq_top_iff'.1 (span_base x) f) using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact (eventually_ge_atTop {a}).mono fun _ l => by simp [proj_base, l (mem_singleton_self a)]
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b; rw [map_add, a, b]
  | smul _ _ _ a => filter_upwards [a] with _ a; rw [map_smul, a]

theorem ext_coord {f g} (h : ∀ a, coord x a f = coord x a g) : f = g := by
  obtain ⟨Δ, a, b⟩ := ((eventually_proj x f).and (eventually_proj x g)).exists
  rw [← a, ← b]; simp only [proj_apply, h]

theorem apply_proj (ψ : R[X][X] →ₗ[R] R) {Δ f} (h : ∀ b ∉ Δ, coord x b f = 0 ∨ ψ (base x b) = 0) : ψ (proj x Δ f) = ψ f := by
  obtain ⟨E, e, l⟩ := ((eventually_proj x f).and (eventually_ge_atTop Δ)).exists
  conv_rhs => rw [← e]
  simp only [proj_apply, map_sum]
  exact sum_subset l fun b _ n => by obtain h | h := h b n <;> simp [h]

variable {x y}

theorem banded {I : Ideal R} {h : ℕ} (p : y.Periodic d) (d0 : 0 < d) (z : I ^ h = ⊥)
    (c : ∀ r, newtonBasisPolynomial₂ (fun b => x (d * r + b)) d - newtonBasisPolynomial₂ y d ∈ I.map C) (l : n + d * (h + 1) ≤ m) : diff y n (newtonBasisPolynomial₂ x m) = 0 := by
  have k (q) : newtonBasisPolynomial₂ x (d * q) ∈ (Ideal.span {newtonBasisPolynomial₂ y d} ⊔ I.map C) ^ q := by
    induction q with
    | zero => simp
    | succ q k =>
      rw [Nat.mul_succ, newtonBasis_add, pow_succ]
      exact Ideal.mul_mem_mul k (by simpa using Submodule.add_mem_sup (Ideal.mem_span_singleton_self (newtonBasisPolynomial₂ y d)) (c q))
  have := Ideal.sup_pow_add_le_pow_sup_pow (k (n / d + 1 + h))
  rw [← Ideal.map_pow, z, Ideal.map_bot, sup_bot_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  refine diff_of_dvd y (Nat.lt_mul_div_succ n d0) (dvd_trans ?_ (this.trans (newtonBasis_dvd_of_le x (by nlinarith [Nat.mul_div_le n d]))))
  simpa using (newtonBasis_mul_add_of_periodic p (n / d + 1) 0).dvd

theorem proj_mul_sub {H : ℕ} (h : ∀ n m, n + H ≤ m → diff y n (newtonBasisPolynomial₂ x m) = 0) {Δ E : Finset (ℕ × ℕ)}
    (e : ∀ a b, a ≤ b → b.1 < a.1 + H → b.2 < a.2 + H → a ∉ E → (a ∈ Δ ↔ b ∈ Δ)) : proj y E * (proj x Δ - proj y Δ) = proj x Δ - proj y Δ := by
  refine ext_base x fun b => ext_coord y fun a => ?_
  rw [Module.End.mul_apply, coord_proj, ite_eq_left_iff]
  intro n
  rw [LinearMap.sub_apply, map_sub, coord_proj, proj_base, apply_ite (coord y a), map_zero]
  by_cases z : coord y a (base x b) = 0
  · simp [z]
  suffices a ∈ Δ ↔ b ∈ Δ by simp [this]
  refine e a b (not_imp_comm.1 (coord_of_not_le y x) z) ?_ ?_ n <;> by_contra! l <;> simp [coord_base_eq, h _ _ l] at z

end SteinbergForms.Sheets.Lines
