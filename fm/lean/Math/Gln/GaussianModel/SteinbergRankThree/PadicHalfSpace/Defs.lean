import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups
open Function Set

variable [Datum]

def IsWall {σ : Type} [Fintype σ] (f : (σ → Cl) → Cl) : Prop :=
  ∃ a : ℚ_[ℓ] × (σ → ℚ_[ℓ]), ‖a‖ = 1 ∧ ∀ x, f x = algebraMap _ _ a.1 + ∑ i, a.2 i • x i

theorem IsWall.comp {σ τ : Type} [Fintype σ] [Fintype τ] {f : (σ → Cl) → Cl} (h : IsWall f) {e : σ → τ} (i : Injective e) :
    IsWall fun x : τ → Cl => f fun j => x (e j) := by
  obtain ⟨a, n, h⟩ := h
  refine ⟨(a.1, extend e a.2 0), ?_, fun x => ?_⟩
  · rw [← n, Prod.norm_def, Prod.norm_def]; congr 1
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    · obtain ⟨j, rfl⟩ | k := em (∃ k, e k = j)
      · simpa [i.extend_apply] using norm_le_pi_norm a.2 j
      · simp [extend_apply' _ _ _ k]
    · simpa [i.extend_apply] using norm_le_pi_norm (extend e a.2 0) (e j)
  · simp only [h]; congr 1
    exact Fintype.sum_of_injective e i _ _ (fun j k => by simp [extend_apply' _ _ _ k]) fun j => by simp [i.extend_apply]

class Leaf (P : Type) where
  Var : Type
  [fintype : Fintype Var]
  coord : P → Var → Cl
  walls : Set ((Var → Cl) → Cl)
  isWall : ∀ a ∈ walls, IsWall a
  coord_injective : Injective coord
  exists_coord (x) : (∃ z, coord z = x) ↔ ∀ a ∈ walls, a x ≠ 0
  bdd (z) : ∃ C, ∀ a ∈ walls, ‖(a (coord z))⁻¹‖₊ ≤ C

export Leaf (Var coord walls coord_injective exists_coord)
attribute [reducible] Leaf.Var
attribute [instance_reducible, instance 100] Leaf.fintype

variable {P Q S : Type} [Leaf P] [Leaf Q] [Leaf S] {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Leaf (A i)] {𝕜 𝕜' : Coef}

theorem wall_ne_zero {a} (h : a ∈ walls (P := P)) (z : P) : a (coord z) ≠ 0 := (exists_coord _).1 ⟨z, rfl⟩ a h

@[reducible] instance : Leaf Cl where
  Var := Unit
  coord z _ := z
  walls := ∅
  isWall := by simp
  coord_injective _ _ h := congrFun h ()
  exists_coord x := iff_of_true ⟨x (), rfl⟩ (by simp)
  bdd := by simp

@[reducible] instance : Leaf Clˣ where
  Var := Unit
  coord z _ := z
  walls := {fun x => x ()}
  isWall := by rintro _ rfl; exact ⟨(0, 1), by simp, by simp⟩
  coord_injective _ _ h := Units.ext (congrFun h ())
  exists_coord x := ⟨by rintro ⟨z, rfl⟩ _ rfl; simp, fun h => ⟨.mk0 _ (h _ rfl), rfl⟩⟩
  bdd z := ⟨‖z.1⁻¹‖₊, by simp⟩

@[reducible] instance : Leaf (P × Q) where
  Var := Var P ⊕ Var Q
  coord z := Sum.elim (coord z.1) (coord z.2)
  walls := (fun a x => a fun j => x (.inl j)) '' walls (P := P) ∪ (fun a x => a fun j => x (.inr j)) '' walls (P := Q)
  isWall := by
    rintro _ (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
    exacts [(Leaf.isWall a h).comp Sum.inl_injective, (Leaf.isWall a h).comp Sum.inr_injective]
  coord_injective _ _ h := Prod.ext (coord_injective (congrArg (· ∘ Sum.inl) h)) (coord_injective (congrArg (· ∘ Sum.inr) h))
  exists_coord x := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨z, rfl⟩ _ (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩) <;> exact wall_ne_zero h _
    · obtain ⟨y, a⟩ := (exists_coord (P := P) fun j => x (.inl j)).2 fun a m => h _ (.inl ⟨a, m, rfl⟩)
      obtain ⟨z, b⟩ := (exists_coord (P := Q) fun j => x (.inr j)).2 fun a m => h _ (.inr ⟨a, m, rfl⟩)
      exact ⟨(y, z), by ext (_ | _) <;> simp [a, b]⟩
  bdd z := by
    obtain ⟨⟨B, b⟩, C, c⟩ := And.intro (Leaf.bdd z.1) (Leaf.bdd z.2)
    refine ⟨B ⊔ C, ?_⟩
    rintro _ (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩); exacts [le_sup_of_le_left (b a h), le_sup_of_le_right (c a h)]

@[reducible] instance : Leaf (∀ i, A i) where
  Var := Σ i, Var (A i)
  coord z v := coord (z v.1) v.2
  walls := ⋃ i, (fun a x => a fun j => x ⟨i, j⟩) '' walls (P := A i)
  isWall := by simp only [mem_iUnion]; rintro _ ⟨i, a, h, rfl⟩; exact (Leaf.isWall a h).comp sigma_mk_injective
  coord_injective _ _ h := funext fun i => coord_injective (congrArg (· ∘ Sigma.mk i) h)
  exists_coord x := by
    refine ⟨?_, fun h => ?_⟩
    · simp only [mem_iUnion]; rintro ⟨z, rfl⟩ _ ⟨i, a, h, rfl⟩; exact wall_ne_zero h (z i)
    · choose z e using fun i => (exists_coord (P := A i) fun j => x ⟨i, j⟩).2 fun a m => h _ (mem_iUnion.2 ⟨i, a, m, rfl⟩)
      exact ⟨z, by simp [e]⟩
  bdd z := by
    choose C c using fun i => Leaf.bdd (z i)
    refine ⟨Finset.univ.sup C, ?_⟩
    simp only [mem_iUnion]; rintro _ ⟨i, a, h, rfl⟩; exact (c i a h).trans (Finset.le_sup (Finset.mem_univ i))

@[ext] structure Hs where
  vec : Fin 3 → Cl
  vec_two : vec 2 = 1
  indep : LinearIndependent ℚ_[ℓ] vec

attribute [simp] Hs.vec_two

namespace Hs

def form (z : Hs) : (Fin 3 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Cl := Fintype.linearCombination _ z.vec

theorem form_apply (z : Hs) (a) : z.form a = ∑ i, a i • z.vec i := rfl
theorem form_injective (z : Hs) : Injective z.form := z.indep.fintypeLinearCombination_injective
@[simp] theorem form_eq_zero {z : Hs} {a} : z.form a = 0 ↔ a = 0 := map_eq_zero_iff _ z.form_injective

def of (v : Fin 3 → Cl) (h : LinearIndependent ℚ_[ℓ] v) : Hs where
  vec := (v 2)⁻¹ • v
  vec_two := by simp [h.ne_zero 2]
  indep := h.map' (LinearMap.mulLeft ℚ_[ℓ] (v 2)⁻¹) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero (h.ne_zero 2))))

def wall (a : Fin 3 → ℚ_[ℓ]) (x : Fin 2 → Cl) : Cl := ∑ i, a i • ![x 0, x 1, 1] i

theorem _root_.SteinbergRankThree.Half.exists_norm_smul {a : ι → ℚ_[ℓ]} (h : a ≠ 0) : ∃ c : ℚ_[ℓ], c ≠ 0 ∧ ‖c • a‖ = 1 := by
  have : Nonempty ι := (ne_iff.1 h).nonempty
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => ‖a i‖₊
  have e : ‖a‖ = ‖a i‖ := congrArg NNReal.toReal e
  have n : a i ≠ 0 := by rwa [← norm_ne_zero_iff, ← e, norm_ne_zero_iff]
  exact ⟨(a i)⁻¹, inv_ne_zero n, by simp [norm_smul, e, n]⟩

theorem wall_coord (a) (z : Hs) : wall a (fun i => z.vec i.castSucc) = z.form a := by simp [wall, form_apply, Fin.sum_univ_three]

@[reducible] instance : Leaf Hs where
  Var := Fin 2
  coord z i := z.vec i.castSucc
  walls := wall '' {a | ‖a‖ = 1}
  isWall := by
    rintro _ ⟨a, h : _ = _, rfl⟩
    refine ⟨(a 2, ![a 0, a 1]), ?_, fun x => by simp [wall, Fin.sum_univ_three, Algebra.algebraMap_eq_smul_one, add_comm]⟩
    rw [← h]; refine congrArg NNReal.toReal (?_ : ‖(a 2, ![a 0, a 1])‖₊ = ‖a‖₊)
    simp only [Prod.nnnorm_def, Pi.nnnorm_def, show (Finset.univ : Finset (Fin 3)) = {2, 0, 1} by decide, Finset.univ_fin2]; simp
  coord_injective y z h := by ext i; fin_cases i; exacts [congrFun h 0, congrFun h 1, by simp]
  exists_coord x := by
    refine ⟨?_, fun h => ⟨⟨![x 0, x 1, 1], rfl, Fintype.linearIndependent_iff.2 fun a e => ?_⟩, by ext i; fin_cases i <;> rfl⟩⟩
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

def factor (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) : Cl := z.form (γ 2)

theorem form_vecMul (z : Hs) (a) (m : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : z.form (Matrix.vecMul a m) = ∑ i, a i • z.form (m i) := by
  simp [Matrix.vecMul_eq_sum]

theorem indep_form (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) : LinearIndependent ℚ_[ℓ] fun i => z.form (γ i) :=
  (Matrix.linearIndependent_rows_of_isUnit γ.isUnit).map' _ (LinearMap.ker_eq_bot.2 z.form_injective)

@[simp] theorem factor_ne_zero (γ z) : factor γ z ≠ 0 := (indep_form γ z).ne_zero 2

@[irreducible] def move (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) : Hs := of _ (indep_form γ z)

instance : SMul (GL (Fin 3) ℚ_[ℓ]) Hs := ⟨move⟩

theorem vec_smul (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) (i) : (γ • z).vec i = (factor γ z)⁻¹ * z.form (γ i) := by
  change (move γ z).vec i = _; rw [move]; rfl

theorem form_smul (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) (a) : (γ • z).form a = (factor γ z)⁻¹ * z.form (Matrix.vecMul a γ) := by
  rw [form_vecMul, form_apply, Finset.mul_sum]; simp [vec_smul]

@[simp] theorem form_one (z : Hs) (i) : z.form ((1 : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) i) = z.vec i := by simp [form_apply, Matrix.one_apply]
@[simp] theorem factor_one (z : Hs) : factor 1 z = 1 := by simp [factor]

theorem factor_mul (γ δ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) : factor (γ * δ) z = factor γ (δ • z) * factor δ z := by
  rw [factor.eq_1 γ, form_smul, mul_comm, mul_inv_cancel_left₀ (by simp)]; rfl

instance : MulAction (GL (Fin 3) ℚ_[ℓ]) Hs where
  one_smul z := by ext; simp [vec_smul]
  mul_smul γ δ z := by ext; simp only [vec_smul, form_smul, factor_mul, mul_inv, mul_assoc]; rfl

instance : MulAction SL(3, ℚ_[ℓ]) Hs := .compHom _ Matrix.SpecialLinearGroup.toGL

theorem sl_smul (γ : SL(3, ℚ_[ℓ])) (z : Hs) : γ • z = γ.toGL • z := rfl

end Hs

@[simp] theorem coord_line (z : Cl) (i) : coord z i = z := rfl
@[simp] theorem coord_units (z : Clˣ) (i) : coord z i = z := rfl
@[simp] theorem coord_inl (z : P × Q) (i) : coord z (Sum.inl i) = coord z.1 i := rfl
@[simp] theorem coord_inr (z : P × Q) (i) : coord z (Sum.inr i) = coord z.2 i := rfl
@[simp] theorem coord_pi (z : ∀ i, A i) (v) : coord z v = coord (z v.1) v.2 := rfl
theorem Hs.coord_eq (z : Hs) (i) : coord z i = z.vec i.castSucc := rfl
@[simp] theorem Hs.wall_coord' (a) (z : Hs) : Hs.wall a (coord z) = z.form a := Hs.wall_coord a z

variable (P) in
def region (R : ℕ) : Set P := {z | (∀ i, ‖coord z i‖₊ ≤ ℓ ^ R) ∧ ∀ a ∈ walls (P := P), ‖(a (coord z))⁻¹‖₊ ≤ ℓ ^ R}

def disc (z : P) (r : ℝ≥0) : Set P := {y | ∀ i, ‖coord y i - coord z i‖₊ ≤ r}

def Coef.Has (𝕜 : Coef) (z : P) : Prop := ∀ i, coord z i ∈ 𝕜

variable (P) in
def generators : Set (P → Cl) := range (fun i z => coord z i) ∪ (fun a z => (a (coord z))⁻¹) '' walls (P := P)

def height (z : P) : ℝ≥0 := 1 ⊔ ⨆ g : generators P, ‖g.1 z‖₊

def Fn (𝕜 : Coef) (P : Type) [Leaf P] : Subalgebra 𝕜.field (P → Cl) := Algebra.adjoin _ (generators P)

variable (𝕜) in
@[fun_prop] def IsFn (f : P → Q) : Prop := ∀ g ∈ generators Q, g ∘ f ∈ Fn 𝕜 P

@[simp] theorem mem_Fn {f : P → Cl} : f ∈ Fn 𝕜 P ↔ IsFn 𝕜 f :=
  ⟨by rintro h _ (⟨_, rfl⟩ | ⟨_, ⟨⟩, _⟩); exact h, fun h => h _ (.inl ⟨(), rfl⟩)⟩

variable (𝕜) in
def Sec (Y : Set P) (ρ : P → ℝ≥0) : Submodule 𝕜.int (P → Cl) where
  carrier := {f | IsFn 𝕜 f ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ ρ z}
  zero_mem' := ⟨mem_Fn.1 (zero_mem _), by simp⟩
  add_mem' a b := ⟨mem_Fn.1 (add_mem (mem_Fn.2 a.1) (mem_Fn.2 b.1)), fun z m =>
    (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a.2 z m) (b.2 z m))⟩
  smul_mem' c f a := ⟨mem_Fn.1 ((Fn 𝕜 P).smul_mem (mem_Fn.2 a.1) ⟨c, c.2.1⟩), fun z m =>
    (nnnorm_mul c.1 (f z)).trans_le (mul_le_of_le_one_of_le c.2.2 (a.2 z m))⟩

theorem mem_Sec {Y : Set P} {ρ f} : f ∈ Sec 𝕜 Y ρ ↔ IsFn 𝕜 f ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ ρ z := .rfl

variable (𝕜) in
def Integral (Y : Set P) : Subalgebra 𝕜.int (P → Cl) :=
  (Sec 𝕜 Y 1).toSubalgebra ⟨mem_Fn.1 (one_mem _), by simp⟩ fun f g a b =>
    ⟨mem_Fn.1 (mul_mem (mem_Fn.2 a.1) (mem_Fn.2 b.1)), fun z m => (nnnorm_mul (f z) (g z)).trans_le (mul_le_one' (a.2 z m) (b.2 z m))⟩

theorem mem_Integral {Y : Set P} {f} : f ∈ Integral 𝕜 Y ↔ IsFn 𝕜 f ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ 1 := .rfl

end SteinbergRankThree.Half
