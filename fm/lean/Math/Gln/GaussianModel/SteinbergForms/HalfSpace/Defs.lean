import Gln.GaussianModel.SteinbergForms.HalfSpace.OnePrime
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights
noncomputable section
namespace SteinbergForms
open SteinbergRankThree.Half Function Set
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef}

@[ext] structure Hs (m : ℕ) where
  vec : Fin (m + 1) → Cl
  vec_last : vec (.last m) = 1
  indep : LinearIndependent ℚ_[ℓ] vec

attribute [simp] Hs.vec_last

variable {m : ℕ}

namespace Hs

def form (z : Hs m) : (Fin (m + 1) → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Cl := Fintype.linearCombination _ z.vec

theorem form_apply (z : Hs m) (a) : z.form a = ∑ i, a i • z.vec i := rfl
theorem form_injective (z : Hs m) : Injective z.form := z.indep.fintypeLinearCombination_injective
@[simp] theorem form_eq_zero {z : Hs m} {a} : z.form a = 0 ↔ a = 0 := map_eq_zero_iff _ z.form_injective

def of (v : Fin (m + 1) → Cl) (h : LinearIndependent ℚ_[ℓ] v) : Hs m where
  vec := (v (.last m))⁻¹ • v
  vec_last := by simp [h.ne_zero (.last m)]
  indep := h.map' (LinearMap.mulLeft ℚ_[ℓ] (v (.last m))⁻¹) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero (h.ne_zero _))))

def wall (a : Fin (m + 1) → ℚ_[ℓ]) (x : Fin m → Cl) : Cl := ∑ i, a i • (Fin.snoc x 1 : Fin (m + 1) → Cl) i

theorem snoc_vec (z : Hs m) : Fin.snoc (fun i => z.vec i.castSucc) 1 = z.vec := z.vec_last ▸ Fin.snoc_init_self _
theorem wall_coord (a) (z : Hs m) : wall a (fun i => z.vec i.castSucc) = z.form a := by rw [wall, snoc_vec, form_apply]

@[reducible] instance : Leaf (Hs m) where
  Var := Fin m
  coord z i := z.vec i.castSucc
  walls := wall '' {a | ‖a‖ = 1}
  isWall := by
    rintro _ ⟨a, h : _ = _, rfl⟩
    refine ⟨(a (.last m), fun i => a i.castSucc), ?_, fun x => by simp [wall, Fin.sum_univ_castSucc, Algebra.algebraMap_eq_smul_one, add_comm]⟩
    rw [← h]; refine congrArg NNReal.toReal (?_ : ‖(a (.last m), fun i : Fin m => a i.castSucc)‖₊ = ‖a‖₊)
    refine eq_of_forall_ge_iff fun c => ?_
    simp only [Prod.nnnorm_def, sup_le_iff, pi_nnnorm_le_iff, Fin.forall_fin_succ' (n := m), and_comm]
  coord_injective y z h := Hs.ext (by rw [← y.snoc_vec, ← z.snoc_vec]; exact congrArg (Fin.snoc · 1) h)
  exists_coord x := by
    refine ⟨?_, fun h => ⟨⟨Fin.snoc x 1, by simp, Fintype.linearIndependent_iff.2 fun a e => ?_⟩, by simp⟩⟩
    · rintro ⟨z, rfl⟩ _ ⟨a, h, rfl⟩; rw [wall_coord, Ne, form_eq_zero]; rintro rfl; simp at h
    · refine congrFun (by_contra fun n => ?_ : a = 0)
      obtain ⟨c, -, k⟩ := exists_norm_smul n
      exact h _ ⟨_, k, rfl⟩ (by simp only [wall, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, e, smul_zero])
  bdd z := by
    obtain ⟨C, -, h⟩ := z.form.injective_iff_antilipschitz.1 z.form_injective
    refine ⟨C, ?_⟩
    rintro _ ⟨a, e : _ = _, rfl⟩
    rw [wall_coord, ← NNReal.coe_le_coe, coe_nnnorm, norm_inv, ← one_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) C.2 (by simpa [e] using h.le_mul_dist a 0)

def factor (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (z : Hs m) : Cl := z.form (γ (.last m))

theorem form_vecMul (z : Hs m) (a) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) : z.form (Matrix.vecMul a M) = ∑ i, a i • z.form (M i) := by
  simp [Matrix.vecMul_eq_sum]

section
variable (γ δ : GL (Fin (m + 1)) ℚ_[ℓ]) (z : Hs m)

theorem indep_form : LinearIndependent ℚ_[ℓ] fun i => z.form (γ i) :=
  (Matrix.linearIndependent_rows_of_isUnit γ.isUnit).map' _ (LinearMap.ker_eq_bot.2 z.form_injective)

@[simp] theorem factor_ne_zero : factor γ z ≠ 0 := (indep_form γ z).ne_zero _

@[irreducible] def move : Hs m := of _ (indep_form γ z)

instance : SMul (GL (Fin (m + 1)) ℚ_[ℓ]) (Hs m) := ⟨move⟩

theorem vec_smul (i) : (γ • z).vec i = (factor γ z)⁻¹ * z.form (γ i) := by
  change (move γ z).vec i = _; rw [move]; rfl

theorem form_smul (a) : (γ • z).form a = (factor γ z)⁻¹ * z.form (Matrix.vecMul a γ) := by
  rw [form_vecMul, form_apply, Finset.mul_sum]; simp [vec_smul]

@[simp] theorem form_one (i) : z.form ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) i) = z.vec i := by simp [form_apply, Matrix.one_apply]
@[simp] theorem factor_one : factor 1 z = 1 := by simp [factor]

theorem factor_mul : factor (γ * δ) z = factor γ (δ • z) * factor δ z := by
  rw [factor.eq_1 γ, form_smul, mul_comm, mul_inv_cancel_left₀ (by simp)]; rfl

instance : MulAction (GL (Fin (m + 1)) ℚ_[ℓ]) (Hs m) where
  one_smul z := by ext; simp [vec_smul]
  mul_smul γ δ z := by ext; simp only [vec_smul, form_smul, factor_mul, mul_inv, mul_assoc]; rfl

instance : MulAction SL(m + 1, ℚ_[ℓ]) (Hs m) := .compHom _ Matrix.SpecialLinearGroup.toGL

theorem sl_smul (γ : SL(m + 1, ℚ_[ℓ])) (z : Hs m) : γ • z = γ.toGL • z := rfl

end

theorem coord_eq (z : Hs m) (i) : coord z i = z.vec i.castSucc := rfl
@[simp] theorem wall_coord' (a) (z : Hs m) : wall a (coord z) = z.form a := wall_coord a z

@[fun_prop] theorem isFn_vec (i) : IsFn 𝕜 fun z : Hs m => z.vec i := by
  induction i using Fin.lastCases with
  | last => simpa using isFn_one
  | cast i => exact isFn_coord (P := Hs m) i

@[fun_prop] theorem isFn_form {f : P → Hs m} (h : IsFn 𝕜 f) (a) : IsFn 𝕜 fun z => (f z).form a := by
  simp only [form_apply]; exact .sum fun i _ => ((isFn_vec i).comp h).smul _

theorem isFn_form_inv {f : P → Hs m} (h : IsFn 𝕜 f) (a) : IsFn 𝕜 fun z => ((f z).form a)⁻¹ := by
  obtain rfl | n := eq_or_ne a 0
  · simpa using isFn_zero
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  have k := ((isFn_iff.1 h).2 _ ⟨_, e, rfl⟩).smul c
  simp only [wall_coord', map_smul] at k
  simpa only [Algebra.smul_def, mul_inv, mul_inv_cancel_left₀ ((map_ne_zero (algebraMap ℚ_[ℓ] Cl)).2 n)] using k

@[fun_prop] theorem isFn_factor (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : IsFn 𝕜 (factor γ) := isFn_form isFn_id _
theorem isFn_factor_inv {f : P → Hs m} (h : IsFn 𝕜 f) (γ) : IsFn 𝕜 fun z => (factor γ (f z))⁻¹ := isFn_form_inv h _

@[fun_prop] theorem isFn_smul {f : P → Hs m} (h : IsFn 𝕜 f) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : IsFn 𝕜 fun z => γ • f z := by
  refine isFn_iff.2 ⟨fun i => by simpa only [coord_eq, vec_smul] using (isFn_factor_inv h γ).mul (isFn_form h _), ?_⟩
  rintro _ ⟨a, -, rfl⟩
  simp only [wall_coord', form_smul, mul_inv, inv_inv]; exact (isFn_form h _).mul (isFn_form_inv h _)

@[fun_prop] theorem isFn_sl_smul {f : P → Hs m} (h : IsFn 𝕜 f) (γ : SL(m + 1, ℚ_[ℓ])) : IsFn 𝕜 fun z => γ • f z := isFn_smul h _


@[fun_prop] theorem isInv_form {f : P → Hs m} (h : IsFn 𝕜 f) (a) : IsInv 𝕜 fun z => (f z).form a := isFn_form_inv h a
@[fun_prop] theorem isInv_factor {f : P → Hs m} (h : IsFn 𝕜 f) (γ) : IsInv 𝕜 fun z => (f z).factor γ := isFn_factor_inv h γ

end Hs

namespace Lam

def slash (k : ℕ) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (f : Hs m → Cl) (z : Hs m) : Cl := (algebraMap _ Cl γ.1.det / z.factor γ ^ (m + 1)) ^ k * f (γ • z)

def logForm (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (z : Hs m) : Cl := algebraMap _ Cl γ.1.det * ∏ i, (z.form (γ i))⁻¹

def canon (z : Hs m) : ℝ≥0 := ⨆ γ, ‖logForm γ z‖₊

def spread (y z : Hs m) : ℝ≥0 := (⨆ a, ‖y.form a / z.form a‖₊) * ⨆ a, ‖z.form a / y.form a‖₊

def gap (y z : Hs m) : ℝ≥0 :=
  (⨆ γ : GL (Fin (m + 1)) ℚ_[ℓ] × GL (Fin (m + 1)) ℚ_[ℓ], ‖logForm γ.1 y * logForm γ.2 z - logForm γ.2 y * logForm γ.1 z‖₊) / (canon y * canon z)

def IsVertex (z : Hs m) : Prop := ∃ γ : GL (Fin (m + 1)) ℚ_[ℓ], γ • z ∈ region (Hs m) 0

end Lam
end SteinbergForms
