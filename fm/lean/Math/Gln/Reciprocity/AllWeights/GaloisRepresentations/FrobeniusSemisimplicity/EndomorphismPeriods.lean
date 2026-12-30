import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

section Helpers

open PeriodRingTheory FontaineMazurTheory.Automorphy.CMFields.Above
open scoped Kronecker

local notation "𝔹" => PeriodRing ℓ

variable {n m : Type} [Fintype n] [Fintype m]

theorem map_der_mul (U V : Matrix n n 𝔹) : (U * V).map (der ℓ) = U.map (der ℓ) * V + U * V.map (der ℓ) := by
  ext; simp [mul_apply, der_mul, Finset.sum_add_distrib]

omit [Fintype n] [Fintype m] in
theorem map_der_kronecker (U : Matrix n n 𝔹) (V : Matrix m m 𝔹) :
    (U ⊗ₖ V).map (der ℓ) = U.map (der ℓ) ⊗ₖ V + U ⊗ₖ V.map (der ℓ) := by
  ext; simp [der_mul]

def stackMap (k n : Type) [Field k] : Matrix n n k →ₗ[k] n × n → k where
  toFun x q := x q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kronecker_stackMap {k : Type} [Field k] (S T x : Matrix n n k) :
    (S ⊗ₖ T) *ᵥ stackMap k n x = stackMap k n (S * (x * Tᵀ)) := by
  funext q
  change ∑ c : n × n, S q.1 c.1 * T q.2 c.2 * x c.1 c.2 = ∑ a, S q.1 a * ∑ b, x a b * T q.2 b
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable [DecidableEq n] [DecidableEq m] {ρ ρ' : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)}
  {π : GalK ℚ_[ℓ] →* Matrix m m (PadicAlgCl ℓ)}

theorem exists_dual_forall (B : PeriodBasis ρ) (eq : ∀ g, ρ' g = (cyc g ^ w)⁻¹ • (ρ g⁻¹)ᵀ) :
    ∃ C : PeriodBasis ρ', (∀ j g, IsWeil j g → (B.mat j g)ᵀ * C.mat j g = ((ℓ ^ j : ℕ) : 𝕜) ^ w • 1) ∧ C.N = -B.Nᵀ := by
  obtain ⟨D, pair⟩ := B.exists_dual_basis eq
  have cancel {X Y : Matrix n n 𝕜} (h : (tt ℓ ^ w * B.ε) • up X = (tt ℓ ^ w * B.ε) • up Y) : X = Y :=
    B.eq_of_smul_up (((isUnit_tt (ℓ := ℓ)).pow w).smul_left_cancel.1 (by simpa only [mul_smul] using h))
  have both (X Y : Matrix n n 𝕜) : (B.A * up X)ᵀ * (D.A * up Y) = (tt ℓ ^ w * B.ε) • up (Xᵀ * Y) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.Aᵀ, pair, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, up_mul, up_transpose]
  refine ⟨D, fun j g hg => cancel ?_, eq_neg_of_add_eq_zero_right (cancel ?_)⟩
  · have middle : (up (ρ g))ᵀ * up (ρ' g) = (cyc g ^ w)⁻¹ • 1 := by
      rw [← up_transpose, ← up_mul, eq, Matrix.mul_smul, ← transpose_mul, ← map_mul ρ, inv_mul_cancel, map_one, transpose_one, map_smul, up_one]
    rw [← both, B.mat_eq hg, D.mat_eq hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (up (ρ g))ᵀ, middle, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, ← transpose_map, ← map_mul_alg, pair, ← up_one, map_smul_alg, map_up, map_mul, map_pow, weil_tt,
      hg.constant B.constant, smul_pow, smul_mul_assoc, smul_assoc, smul_smul, mul_pow, mul_comm _ (cyc g ^ w),
      inv_mul_cancel_left₀ (pow_ne_zero w (cyc_ne_zero g)), map_smul, Nat.cast_pow, smul_comm]
  · have a := both B.N 1
    have b := both 1 D.N
    simp only [up_one, Matrix.mul_one, transpose_one, Matrix.one_mul, PeriodBasis.N_eq] at a b
    rw [map_add, smul_add, ← a, ← b, ← transpose_map, ← map_der_mul, pair]
    ext x y
    by_cases e : x = y <;> simp [e, der_tt_mul, der_constant B.constant]

variable (B : PeriodBasis ρ) (C : PeriodBasis ρ') {P : Matrix m (n × n) (PadicAlgCl ℓ)}

theorem isSmooth_kronecker (comm : ∀ g, P * (ρ g ⊗ₖ ρ' g) = π g * P) : IsSmooth π (up P * (B.A ⊗ₖ C.A)) :=
  (B.eventually_left.and C.eventually_left).mono fun g k =>
    Fixes.mul_left (ρ := fun g => ρ g ⊗ₖ ρ' g) (ρ' := π) (U := B.A ⊗ₖ C.A) (by
      have a : up (ρ g) * B.A.map (act g) = B.A := k.1
      have b : up (ρ' g) * C.A.map (act g) = C.A := k.2
      change up (ρ g ⊗ₖ ρ' g) * (B.A ⊗ₖ C.A).map (act g) = B.A ⊗ₖ C.A
      rw [up_kronecker, AtEll.map_kronecker, ← mul_kronecker_mul, a, b]) (comm g)

theorem mat_mul_coords (comm : ∀ g, P * (ρ g ⊗ₖ ρ' g) = π g * P) (G : PeriodBasis π) {j g} (hg : IsWeil j g) :
    G.mat j g * G.coords (up P * (B.A ⊗ₖ C.A)) = G.coords (up P * (B.A ⊗ₖ C.A)) * (B.mat j g ⊗ₖ C.mat j g) := by
  rw [← (isSmooth_kronecker B C comm).coords_weil G hg, ← coords_mul_up]
  refine congrArg G.coords ?_
  rw [map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, ← comm, up_mul, Matrix.mul_assoc, Matrix.mul_assoc, up_kronecker, up_kronecker,
    AtEll.map_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, B.mat_eq hg, C.mat_eq hg]

theorem N_mul_coords (comm : ∀ g, P * (ρ g ⊗ₖ ρ' g) = π g * P) (G : PeriodBasis π) :
    G.N * G.coords (up P * (B.A ⊗ₖ C.A)) =
      G.coords (up P * (B.A ⊗ₖ C.A)) * (B.N ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix n n 𝕜) ⊗ₖ C.N) := by
  rw [← (isSmooth_kronecker B C comm).coords_der G, ← coords_mul_up]
  refine congrArg G.coords ?_
  rw [map_up_mul, Matrix.mul_assoc, map_der_kronecker, map_add, Matrix.mul_add (B.A ⊗ₖ C.A), up_kronecker, up_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, up_one, Matrix.mul_one, Matrix.mul_one, B.N_eq, C.N_eq]

theorem eq_zero_of_smul_kronecker {η : 𝔹} (mem : η ∈ constants ℓ) (val : value ℓ η = 1) {X : Matrix (n × n) Unit 𝕜}
    (zero : η • (B.A ⊗ₖ C.A * up X) = 0) : X = 0 := by
  have key : (η * (B.ε * C.ε)) • up X = 0 := by
    have := congrArg (B.A' ⊗ₖ C.A' * ·) zero
    simp only [Matrix.mul_zero] at this
    rwa [Matrix.mul_smul, ← Matrix.mul_assoc, ← mul_kronecker_mul, B.mul', C.mul', smul_kronecker, kronecker_smul, one_kronecker_one,
      smul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul] at this
  have one : value ℓ (η * (B.ε * C.ε)) = 1 := by
    rw [value_mul mem (mul_mem B.constant C.constant), value_mul B.constant C.constant, val, B.value_eq, C.value_eq, one_mul, one_mul]
  ext a b
  have entry : (η * (B.ε * C.ε)) * algebraMap 𝕜 𝔹 (X a b) = 0 := congrFun₂ key a b
  have := congrArg (value ℓ) entry
  rw [mul_comm, ← Algebra.smul_def, map_smul, one, map_zero, smul_eq_mul, mul_one] at this
  exact this

end Helpers

open PeriodRingTheory FontaineMazurTheory.Automorphy.CMFields.Above in
open scoped Kronecker in
theorem exists_isEndMaps_above (D : Decomposition w R) (a : IsAdmissible R) (E : Embedding ℓ 𝔓) (B : PeriodBasis (R.comp (Periods.restrict E.e)))
    {φ : 𝔓.group} (deg : HasDegree 1 φ) : ∃ V y, IsEndMaps D (B.weilDeligne E) φ V y := by
  classical
  obtain ⟨C, pair, neg⟩ := exists_dual_forall (w := w) (ρ' := (twist (dual R) w).comp (Periods.restrict E.e)) B
    (fun g => by simp [← Periods.algebraMap_tate, Periods.tate_restrict, cyc_apply])
  have G (i : D.ι) : PeriodBasis ((D.rep i).comp (Periods.restrict E.e)) :=
    ((D.admissible a i).nonempty_frame E.e).some.nonempty_basis.some
  have comm (i : D.ι) (g : GalK ℚ_[ℓ]) : D.proj i * (R.comp (Periods.restrict E.e) g ⊗ₖ (twist (dual R) w).comp (Periods.restrict E.e) g) =
      (D.rep i).comp (Periods.restrict E.e) g * D.proj i := D.comm i _
  let Y (i : D.ι) : Matrix (Fin (D.rank i)) (Fin r × Fin r) 𝕜 := (G i).coords (up (D.proj i) * (B.A ⊗ₖ C.A))
  have moves (i : D.ι) (x : Matrix (Fin r) (Fin r) 𝕜) {j : ℕ} {g : GalK ℚ_[ℓ]} (hg : IsWeil j g) :
      (G i).mat j g *ᵥ (Y i *ᵥ stackMap 𝕜 (Fin r) x) = Y i *ᵥ stackMap 𝕜 (Fin r) (B.mat j g * (x * (C.mat j g)ᵀ)) := by
    rw [mulVec_mulVec, mat_mul_coords B C (comm i) (G i) hg, ← mulVec_mulVec, kronecker_stackMap]
  have left {j : ℕ} {g : GalK ℚ_[ℓ]} (hg : IsWeil j g) : (C.mat j g)ᵀ * B.mat j g = ((ℓ ^ j : ℕ) : 𝕜) ^ w • 1 := by
    have := congrArg transpose (pair j g hg)
    rwa [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at this
  refine ⟨fun i => (G i).weilDeligne E, fun i => (Y i).mulVecLin ∘ₗ stackMap 𝕜 (Fin r), fun i => .inr ⟨D.admissible a i, E, G i, rfl⟩,
    fun x hN hI i => ⟨?_, fun τ hτ => ?_⟩, fun i x => ?_, fun x zero => ?_⟩
  · change (G i).N *ᵥ (Y i *ᵥ stackMap 𝕜 (Fin r) x) = 0
    have hN' : x * B.N = B.N * x := hN
    rw [mulVec_mulVec, N_mul_coords B C (comm i) (G i), ← mulVec_mulVec, add_mulVec, kronecker_stackMap, kronecker_stackMap, ← map_add, neg,
      transpose_one, Matrix.mul_one, Matrix.one_mul, transpose_neg, transpose_transpose, Matrix.mul_neg, hN', add_neg_cancel, map_zero,
      mulVec_zero]
  · change (G i).mat 0 (E.lift τ) *ᵥ (Y i *ᵥ stackMap 𝕜 (Fin r) x) = Y i *ᵥ stackMap 𝕜 (Fin r) x
    have hI' : x * B.mat 0 (E.lift τ) = B.mat 0 (E.lift τ) * x := hI τ hτ
    have one := left (E.isWeil hτ)
    rw [pow_zero, Nat.cast_one, one_pow, one_smul] at one
    rw [moves i x (E.isWeil hτ), ← Matrix.mul_assoc, ← hI', Matrix.mul_assoc, mul_eq_one_comm.1 one, Matrix.mul_one]
  · change (G i).mat 1 (E.lift φ) *ᵥ (Y i *ᵥ stackMap 𝕜 (Fin r) x) =
      ((p : ℕ) : 𝕜) ^ w • (Y i *ᵥ stackMap 𝕜 (Fin r) (B.mat 1 (E.lift φ) * x * (B.mat 1 (E.lift φ))⁻¹))
    have one := left (E.isWeil deg)
    rw [pow_one] at one
    have ne : (ℓ : 𝕜) ^ w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ.out.ne_zero)
    have inv : (B.mat 1 (E.lift φ))⁻¹ = ((ℓ : 𝕜) ^ w)⁻¹ • (C.mat 1 (E.lift φ))ᵀ :=
      Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, one, inv_smul_smul₀ ne])
    have cast : ((p : ℕ) : 𝕜) = (ℓ : 𝕜) := congrArg Nat.cast E.eq
    rw [moves i x (E.isWeil deg), inv, cast, ← mulVec_smul, ← map_smul, Matrix.mul_smul, smul_inv_smul₀ ne, Matrix.mul_assoc]
  · have each (i : D.ι) : ∃ η ∈ constants ℓ, value ℓ η = 1 ∧
        η • (up (D.proj i) * (B.A ⊗ₖ C.A) * up (replicateCol Unit (stackMap 𝕜 (Fin r) x))) = 0 := by
      refine ((isSmooth_kronecker B C (comm i)).mul_up _).exists_smul_eq_zero (G i) ?_
      have z : Y i *ᵥ stackMap 𝕜 (Fin r) x = 0 := zero i
      rw [coords_mul_up, ← replicateCol_mulVec, z, replicateCol_zero]
    choose η mem val kills using each
    have both : ∏ i, η i ∈ constants ℓ ∧ value ℓ (∏ i, η i) = 1 :=
      Finset.prod_induction η (fun c => c ∈ constants ℓ ∧ value ℓ c = 1)
        (fun c d hc hd => ⟨mul_mem hc.1 hd.1, by rw [value_mul hc.1 hd.1, hc.2, hd.2, one_mul]⟩)
        ⟨one_mem _, by simpa using value_algebraMap (ℓ := ℓ) 1⟩ fun i _ => ⟨mem i, val i⟩
    have col : replicateCol Unit (stackMap 𝕜 (Fin r) x) = 0 := by
      refine eq_zero_of_smul_kronecker B C both.1 both.2 ?_
      rw [← Matrix.one_mul (B.A ⊗ₖ C.A * _), ← up_one, ← D.sum, map_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem η (Finset.mem_univ i)
      rw [e, mul_comm (η i), mul_smul, up_mul, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_assoc (up (D.proj i)), kills i,
        Matrix.mul_zero, smul_zero]
    exact Matrix.ext fun s t => congrFun₂ col (s, t) ()

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
