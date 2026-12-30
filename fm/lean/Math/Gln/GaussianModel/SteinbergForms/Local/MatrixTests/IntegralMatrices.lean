import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm

noncomputable section

namespace SteinbergForms.Local.Lengths

open GaussianFoundations Maass SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {κ μ ν ρ : σ → Type} {α l m n : Type} {s t r C : ℝ} {i : σ}

theorem ell_gt : (1 : ℝ) < ℓ := Bop.one_lt

theorem ell_pos : (0 : ℝ) < ℓ := one_pos.trans ell_gt

theorem small_gt (t) (i : σ) : 0 < small t i := Real.rpow_pos_of_pos ell_pos _

theorem small_mul (s t) (i : σ) : small s i * small t i = small (s + t) i := by simp only [small, ← Real.rpow_add ell_pos]; ring_nf

theorem small_le_small (h : t ≤ s) (i : σ) : small s i ≤ small t i := Real.rpow_le_rpow_of_exponent_le ell_gt.le (by gcongr)

theorem small_eq_pow (t) (i : σ) : small t i = ((ℓ : ℝ) ^ (-t)) ^ σ.N i := Real.rpow_mul_natCast ell_pos.le ..

theorem mul_small_le (C : ℝ) (h : t < s) : ∀ᶠ i : σ in σ.𝒰, C * small s i ≤ small t i := by
  have := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow ell_gt (show 0 < -(t - s) by linarith))).comp σ.tendsto_N
  filter_upwards [this.eventually_ge_atTop C] with i h
  rw [← sub_add_cancel t s, ← small_mul, small_eq_pow (t - s)]
  exact mul_le_mul_of_nonneg_right h (small_gt ..).le

variable (σ) in
theorem exists_scalar (t : ℝ) : ∃ π : σ → Cl, (OrdScalar fun i => (π i)⁻¹) ∧ (∀ (𝕜 : Coef) i, π i ∈ 𝕜) ∧
    ∀ i, π i ≠ 0 ∧ ‖π i‖ ≤ small t i ∧ ‖(π i)⁻¹‖ ≤ ℓ * small (-t) i := by
  have e (i : σ) : ‖ℓ * ellPow t i‖ = (ℓ : ℝ) ^ (-(⌊t * σ.N i⌋ + 1 : ℝ)) := by
    rw [Real.rpow_neg ell_pos.le, Real.rpow_add ell_pos]; simp [ellPow]
  refine ⟨fun i => ℓ * ellPow t i, by simp only [mul_inv]; fun_prop, fun 𝕜 i => mul_mem (natCast_mem ..) (by simp), fun i => ⟨?_, ?_, ?_⟩⟩
  · exact norm_pos_iff.1 (e i ▸ Real.rpow_pos_of_pos ell_pos _)
  · exact (e i).trans_le (Real.rpow_le_rpow_of_exponent_le ell_gt.le (by linarith [Int.lt_floor_add_one (t * σ.N i)]))
  · rw [norm_inv, e, ← Real.rpow_neg ell_pos.le, small, mul_comm (ℓ : ℝ), ← Real.rpow_add_one ell_pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le ell_gt.le (by linarith [Int.floor_le (t * σ.N i)])

attribute [fun_prop] IsInt

section
variable {a b : ∀ i, Matrix (μ i) (κ i) Cl}

theorem int_mono {𝕜 𝕜' : Coef} (l : 𝕜 ≤ 𝕜') : 𝕜.int ≤ 𝕜'.int := fun _ h => ⟨l h.1, h.2⟩

theorem eventually_entries (h : IsInt a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ i, Entries 𝕜.int (a i) :=
  let ⟨𝕜, h⟩ := h; (eventually_ge_atTop 𝕜).mono fun _ l i u v => int_mono l (h i u v)

theorem exists_entries {b : ∀ i, Matrix (ν i) (ρ i) Cl} (h : IsInt a) (k : IsInt b) : ∃ 𝕜 : Coef, (∀ i, Entries 𝕜.int (a i)) ∧ ∀ i, Entries 𝕜.int (b i) :=
  ((eventually_entries h).and (eventually_entries k)).exists

theorem entry_le (h : IsInt a) (i u v) : ‖a i u v‖ ≤ 1 := let ⟨_, h⟩ := h; (h i u v).2

theorem ordinary (h : IsInt a := by fun_prop) : Ordinary a := let ⟨𝕜, h⟩ := h; .of_int 𝕜 h

@[fun_prop] theorem isInt_zero : IsInt fun i => (0 : Matrix (μ i) (κ i) Cl) := ⟨⊥, fun _ => Entries.zero⟩

@[fun_prop] theorem isInt_one [∀ i, DecidableEq (κ i)] : IsInt fun i => (1 : Matrix (κ i) (κ i) Cl) := ⟨⊥, fun _ => Entries.one⟩

@[fun_prop] theorem isInt_add (h : IsInt a) (k : IsInt b) : IsInt fun i => a i + b i := (exists_entries h k).imp fun _ h i => (h.1 i).add (h.2 i)

@[fun_prop] theorem isInt_sub (h : IsInt a) (k : IsInt b) : IsInt fun i => a i - b i := (exists_entries h k).imp fun _ h i => (h.1 i).sub (h.2 i)

@[fun_prop] theorem isInt_mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (ν i) Cl} (h : IsInt a) (k : IsInt b) : IsInt fun i => a i * b i :=
  (exists_entries h k).imp fun _ h i => (h.1 i).mul (h.2 i)

@[fun_prop] theorem isInt_kronecker {b : ∀ i, Matrix (ν i) (ρ i) Cl} (h : IsInt a) (k : IsInt b) : IsInt fun i => a i ⊗ₖ b i :=
  (exists_entries h k).imp fun _ h i _ _ => mul_mem (h.1 i _ _) (h.2 i _ _)

@[fun_prop] theorem isInt_submatrix (h : IsInt a) (e : ∀ i, ν i → μ i) (f : ∀ i, ρ i → κ i) : IsInt fun i => (a i).submatrix (e i) (f i) :=
  h.imp fun _ h i _ _ => h i _ _

end

variable [Fintype n] {a : Matrix m n Cl} {v : n → Cl} {𝕜 : Coef}

theorem approxKernel_mul_iff [Fintype l] {b : Matrix n l Cl} {v} : ApproxAnnihilates (a * b) r v ↔ ApproxAnnihilates a r (b *ᵥ v) := by simp [ApproxAnnihilates]

theorem _root_.SteinbergForms.Local.ApproxAnnihilates.mono (h : ApproxAnnihilates a r v) (l : r ≤ s) : ApproxAnnihilates a s v := fun u => (h u).trans l

theorem approxAnnihilates_iff [Fintype m] (p : 0 ≤ r) : ApproxAnnihilates a r v ↔ ‖a *ᵥ v‖ ≤ r := (pi_norm_le_iff_of_nonneg p).symm

theorem dot_le {x : n → Cl} (p : 0 ≤ r) (h : ∀ k, ‖x k‖ ≤ 1) (k : ∀ k, ‖v k‖ ≤ r) : ‖x ⬝ᵥ v‖ ≤ r := by
  simpa using Adic.norm_dotProduct_le zero_le_one p h k

theorem le_one_iff : ‖v‖ ≤ 1 ↔ ∀ k, ‖v k‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one

theorem mulVec_le [Fintype m] (h : ∀ u k, ‖a u k‖ ≤ 1) (v) : ‖a *ᵥ v‖ ≤ ‖v‖ := by simpa using Adic.norm_mulVec_le zero_le_one h v

theorem approxKernel_kronecker_iff_left [Fintype l] {b : Matrix α l Cl} {v} : ApproxAnnihilates (a ⊗ₖ b) r v ↔ ∀ u, ApproxAnnihilates a r fun k => (b *ᵥ fun l => v (k, l)) u := by
  simp only [ApproxAnnihilates, Adic.kronecker_mulVec_apply, Prod.forall]; exact forall_comm

theorem approxKernel_kronecker_iff_right [Fintype l] {b : Matrix α l Cl} {v} : ApproxAnnihilates (a ⊗ₖ b) r v ↔ ∀ u, ApproxAnnihilates b r fun l => (a *ᵥ fun k => v (k, l)) u := by
  simp only [ApproxAnnihilates, Prod.forall, mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem approxKernel_iff_columns (p : 0 ≤ r) : ApproxAnnihilates a r v ↔ ∀ x ∈ 𝕜.columns aᵀ, ‖x ⬝ᵥ v‖ ≤ r := by
  refine ⟨fun h x m => ?_, fun h u => h _ (Coef.col_mem aᵀ u)⟩
  induction m using Submodule.span_induction with
  | mem x m => obtain ⟨u, rfl⟩ := m; exact h u
  | zero => simpa
  | add x y _ _ a b => rw [add_dotProduct]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
  | smul c x _ a => rw [smul_dotProduct]; exact (norm_mul c.1 _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans a)

theorem exists_factor [Fintype m] {b : Matrix l n Cl} {π : Cl} (h : Entries 𝕜 a) (k : π ∈ 𝕜) (z : π ≠ 0) (d : ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates a ‖π‖ v → ApproxAnnihilates b r v) :
    ∃ c : Matrix l m Cl, (∃ e : Matrix n m Cl, Entries 𝕜.int e ∧ c = b * e) ∧ (∀ u v, ‖c u v‖ ≤ r) ∧ ∀ u v, ‖(b - π⁻¹ • c * a) u v‖ ≤ r := by
  classical
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := Coef.exists_threshold (h.smul (inv_mem k))
  have key {α : Type} {e : Matrix n α Cl} (h : Entries 𝕜.int e) (k : Entries 𝕜.int (π⁻¹ • a * e)) (u v) : ‖(b * e) u v‖ ≤ r :=
    d (e · v) (le_one_iff.2 (h.norm_le · v)) (fun u => by
      have := k.norm_le u v
      rwa [Matrix.smul_mul, Matrix.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 z)] at this) u
  refine ⟨b * c, ⟨c, h₁, rfl⟩, key h₁ h₃, ?_⟩
  have := key (Entries.one.sub h₂) (by rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc])
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using this

variable [∀ i, Fintype (κ i)]

@[fun_prop] theorem isInt_square (a : ∀ i, Matrix (μ i) (κ i) Cl) : IsInt (square a) := by
  unfold square; split_ifs with h
  exacts [h.choose_spec.1, isInt_zero]

theorem exists_square (h : Entries 𝕜.int a) : ∃ s : Matrix n n Cl, Entries 𝕜.int s ∧ ∀ v r, 0 ≤ r → (ApproxAnnihilates s r v ↔ ApproxAnnihilates a r v) := by
  have l : 𝕜.columns aᵀ ≤ 𝕜.cube _ 1 := Coef.columns_le_cube.2 fun u v => by simpa using Coef.mem_int'.1 (h v u)
  obtain ⟨s, e⟩ := Coef.exists_columns l (one_mem _)
  exact ⟨sᵀ, fun u v => Coef.mem_int'.2 (by simpa using Coef.columns_le_cube.1 (e.trans_le l) v u),
    fun v r p => by simp only [approxKernel_iff_columns (𝕜 := 𝕜) p, transpose_transpose, e]⟩

theorem approxKernel_square_iff {a : ∀ i, Matrix (μ i) (κ i) Cl} (h : IsInt a) (p : 0 ≤ r) {v} : ApproxAnnihilates (square a i) r v ↔ ApproxAnnihilates (a i) r v := by
  have : ∃ s : ∀ i, Matrix (κ i) (κ i) Cl, IsInt s ∧ ∀ i v r, 0 ≤ r → (ApproxAnnihilates (s i) r v ↔ ApproxAnnihilates (a i) r v) := by
    obtain ⟨𝕜, h⟩ := h
    choose s k e using fun i => exists_square (h i)
    exact ⟨s, ⟨𝕜, k⟩, e⟩
  unfold square; rw [dite_eq_left_of_eq_true (eq_true this)]
  exact this.choose_spec.2 i v r p

end SteinbergForms.Local.Lengths
