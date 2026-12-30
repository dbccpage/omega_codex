import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.Lattice
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace RamanujanBound
open IsLocalRing
open scoped Pointwise MatrixGroups
variable (O K : Type) [CommRing O] [Field K] [Algebra O K] (n : ℕ)

@[ext] structure Lat where
  sub : Submodule O (Fin n → K)
  [isLattice : sub.IsLattice K]
attribute [instance] Lat.isLattice

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

def residues : ℕ := Nat.card (ResidueField O)

def unif : O := (IsDiscreteValuationRing.exists_irreducible O).choose

theorem irreducible_unif : Irreducible (unif O) := (IsDiscreteValuationRing.exists_irreducible O).choose_spec

def unifUnit : Kˣ := Units.mk0 (algebraMap O K (unif O)) (by simpa using (irreducible_unif O).ne_zero)

namespace Lat

def std : Lat O K n where
  sub := Submodule.span O (Set.range (Pi.basisFun K (Fin n)))
  isLattice := ⟨Submodule.fg_span (Set.finite_range _), by rw [Submodule.span_span_of_tower, Module.Basis.span_eq]⟩

variable {O K n}

instance instInhabited : Inhabited (Lat O K n) := ⟨std O K n⟩

instance : Lattice (Lat O K n) where
  __ := PartialOrder.lift sub fun _ _ => Lat.ext
  sup A B := ⟨A.sub ⊔ B.sub⟩
  inf A B := ⟨A.sub ⊓ B.sub⟩
  le_sup_left A _ := le_sup_left (a := A.sub)
  le_sup_right A _ := le_sup_right (a := A.sub)
  sup_le A _ _ := sup_le (a := A.sub)
  inf_le_left A _ := inf_le_left (a := A.sub)
  inf_le_right A _ := inf_le_right (a := A.sub)
  le_inf _ _ _ := le_inf (α := Submodule O _)

theorem le_def {A B : Lat O K n} : A ≤ B ↔ A.sub ≤ B.sub := Iff.rfl
@[simp] theorem sub_sup (A B : Lat O K n) : (A ⊔ B).sub = A.sub ⊔ B.sub := rfl
@[simp] theorem sub_inf (A B : Lat O K n) : (A ⊓ B).sub = A.sub ⊓ B.sub := rfl

instance : MulAction (GL (Fin n) K) (Lat O K n) where
  smul g A := {
    sub := g • A.sub
    isLattice := ⟨A.isLattice.fg.map _, by
      refine (Submodule.map_span (DistribMulAction.toLinearEquiv K (Fin n → K) g).toLinearMap A.sub).symm.trans ?_
      rw [A.isLattice.span_eq_top]
      exact eq_top_iff.2 fun x _ => ⟨g⁻¹ • x, trivial, smul_inv_smul g x⟩⟩ }
  one_smul A := Lat.ext (one_smul (GL (Fin n) K) A.sub)
  mul_smul g h A := Lat.ext (mul_smul g h A.sub)

instance : MulAction SL(n, K) (Lat O K n) := .compHom _ Matrix.SpecialLinearGroup.toGL

theorem sl_smul (γ : SL(n, K)) (A : Lat O K n) : γ • A = γ.toGL • A := rfl
theorem sub_smul (g : GL (Fin n) K) (A : Lat O K n) : (g • A).sub = g • A.sub := rfl

def scale (a : ℤ) (A : Lat O K n) : Lat O K n := Matrix.GeneralLinearGroup.scalar (Fin n) (unifUnit O K ^ a) • A

def torus : (Fin n → Kˣ) →* GL (Fin n) K :=
  (Units.map (Matrix.diagonalRingHom (Fin n) K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

variable (O K) in
def diag (μ : Fin n → ℤ) : Lat O K n := torus (fun i => unifUnit O K ^ μ i) • std O K n

variable {A B : Lat O K n} {g : GL (Fin n) K} {a b : ℤ} {x : Fin n → K} {μ ν : Fin n → ℤ}

theorem torus_val (t : Fin n → Kˣ) : (torus t).1 = .diagonal fun i => (t i).1 := rfl
theorem gl_smul : g • x = g.1.mulVec x := rfl
theorem torus_smul (t : Fin n → Kˣ) (i) : (torus t • x) i = t i * x i := Matrix.mulVec_diagonal ..
theorem det_torus (t : Fin n → Kˣ) : (torus t).det = ∏ i, t i := Units.ext (by simp [torus_val])

theorem mem_smul : x ∈ (g • A).sub ↔ g⁻¹ • x ∈ A.sub := A.sub.mem_map_equiv (e := DistribMulAction.toLinearEquiv O (Fin n → K) g)

theorem mem_std : x ∈ (std O K n).sub ↔ ∀ i, x i ∈ (algebraMap O K).range :=
  ((Pi.basisFun K (Fin n)).mem_span_iff_repr_mem O x).trans (by simp)

theorem sub_smul_std : (g • std O K n).sub = .span O (.range g.1.col) := by
  refine (Submodule.map_span (DistribMulAction.toLinearEquiv O (Fin n → K) g).toLinearMap _).trans ?_
  simp [← Set.range_comp, Function.comp_def, gl_smul]

@[simp] theorem smul_le_smul : g • A ≤ g • B ↔ A ≤ B :=
  ⟨fun h x m => by simpa [mem_smul] using @h (g • x) (by simpa [mem_smul]), fun h _ m => mem_smul.2 (h (mem_smul.1 m))⟩

@[simps!] def smulIso (g : GL (Fin n) K) : Lat O K n ≃o Lat O K n := ⟨MulAction.toPerm g, smul_le_smul⟩

theorem smul_sup : g • (A ⊔ B) = g • A ⊔ g • B := (smulIso g).map_sup A B
theorem smul_inf : g • (A ⊓ B) = g • A ⊓ g • B := (smulIso g).map_inf A B

theorem scale_eq : A.scale a = torus (fun _ : Fin n => unifUnit O K ^ a) • A := rfl
@[simp] theorem scale_le_scale : A.scale a ≤ B.scale a ↔ A ≤ B := smul_le_smul
@[simp] theorem scale_zero : A.scale 0 = A := by simp [scale]
@[simp] theorem scale_scale : (A.scale a).scale b = A.scale (a + b) := by rw [add_comm]; simp only [scale, zpow_add, map_mul, mul_smul]
theorem scale_le_iff : A.scale a ≤ B ↔ A ≤ B.scale (-a) := by rw [← scale_le_scale (a := -a)]; simp
theorem scale_sup : (A ⊔ B).scale a = A.scale a ⊔ B.scale a := smul_sup
theorem scale_inf : (A ⊓ B).scale a = A.scale a ⊓ B.scale a := smul_inf

theorem smul_scale : g • A.scale a = (g • A).scale a := by
  rw [scale, scale, ← mul_smul, ← mul_smul, Matrix.GeneralLinearGroup.scalar_commute]

theorem mem_scale : x ∈ (A.scale a).sub ↔ (unifUnit O K ^ (-a)).1 • x ∈ A.sub := by
  rw [scale_eq, mem_smul, ← map_inv]
  exact .of_eq (congrArg _ (funext fun i => by rw [torus_smul]; simp))

theorem scale_one_le : B.scale 1 ≤ A ↔ ∀ x ∈ B.sub, unif O • x ∈ A.sub := by
  rw [scale_le_iff]
  exact forall₂_congr fun x _ => by simp [mem_scale, unifUnit]

theorem zpow_mem_range : (unifUnit O K ^ a).1 ∈ (algebraMap O K).range ↔ 0 ≤ a := by
  refine ⟨fun ⟨y, e⟩ => not_lt.1 fun l => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero l
    have : unif O ^ (k + 1) * y = 1 := IsFractionRing.injective O K (by
      rw [map_mul, e, zpow_negSucc, map_one, map_pow]; exact (unifUnit O K ^ (k + 1)).mul_inv)
    exact (irreducible_unif O).not_isUnit ((isUnit_pow_iff k.succ_ne_zero).1 (.of_mul_eq_one _ this))
  · lift a to ℕ using h
    exact ⟨unif O ^ a, by simp [unifUnit]⟩

theorem mem_diag : x ∈ (diag O K μ).sub ↔ ∀ i, (unifUnit O K ^ (-μ i)).1 * x i ∈ (algebraMap O K).range := by
  simp only [diag, mem_smul, mem_std, ← map_inv, torus_smul, Pi.inv_apply, zpow_neg]

theorem smul_std_le : g • std O K n ≤ std O K n ↔ ∀ i j, g i j ∈ (algebraMap O K).range := by
  rw [le_def, sub_smul_std, Submodule.span_le, Set.range_subset_iff, forall_comm]
  exact forall_congr' fun _ => mem_std

@[simp] theorem diag_zero : diag O K 0 = std O K n := by simp [diag, ← Pi.one_def]

@[simp] theorem diag_le_diag : diag O K μ ≤ diag O K ν ↔ ν ≤ μ := by
  rw [← smul_le_smul (g := (torus fun i => unifUnit O K ^ ν i)⁻¹), diag, diag, inv_smul_smul, ← mul_smul, ← map_inv, ← map_mul, smul_std_le]
  refine forall_congr' fun i => ?_
  simp only [torus_val, Matrix.diagonal_apply, Pi.mul_apply, Pi.inv_apply, ← zpow_neg, ← zpow_add]
  rw [← sub_nonneg, ← zpow_mem_range (O := O) (K := K), neg_add_eq_sub]
  exact ⟨fun h => by simpa only [ite_true] using h i, fun h j => by split_ifs; exacts [h, zero_mem _]⟩

theorem scale_diag : (diag O K μ).scale a = diag O K fun i => a + μ i := by
  simp only [scale_eq, diag, ← mul_smul, ← map_mul, zpow_add, Pi.mul_def]

theorem smul_std_eq : g • std O K n = std O K n ↔ g ∈ (Matrix.GeneralLinearGroup.map (algebraMap O K)).range := by
  have : g • std O K n = std O K n ↔ g • std O K n ≤ std O K n ∧ g⁻¹ • std O K n ≤ std O K n := by
    rw [le_antisymm_iff, ← smul_le_smul (g := g) (A := g⁻¹ • _), smul_inv_smul]
  rw [this, smul_std_le, smul_std_le]
  refine ⟨fun ⟨p, q⟩ => ?_, fun ⟨k, e⟩ => e ▸ ⟨fun i j => ⟨k i j, rfl⟩, fun i j => ⟨k⁻¹.1 i j, rfl⟩⟩⟩
  choose x hx using p
  choose y hy using q
  have p : (Matrix.of x).map (algebraMap O K) = g.1 := Matrix.ext hx
  have q : (Matrix.of y).map (algebraMap O K) = g⁻¹.1 := Matrix.ext hy
  refine ⟨⟨.of x, .of y, ?_, ?_⟩, Units.ext p⟩ <;> refine Matrix.map_injective (IsFractionRing.injective O K) ?_ <;>
    simp only [Matrix.map_mul, p, q, Units.mul_inv, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem torus_unit_smul (u : Fin n → Oˣ) : torus (fun i => (u i).map (algebraMap O K).toMonoidHom) • diag O K μ = diag O K μ := by
  rw [diag, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, smul_left_cancel_iff, smul_std_eq]
  exact ⟨Units.map (Matrix.diagonalRingHom (Fin n) O).toMonoidHom (MulEquiv.piUnits.symm u), Units.ext (Matrix.diagonal_map (map_zero _))⟩

variable (O) in
theorem exists_unit_mul (t : Kˣ) : ∃ (u : Oˣ) (a : ℤ), t = u.map (algebraMap O K).toMonoidHom * unifUnit O K ^ a := by
  obtain ⟨a, u, e⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (irreducible_unif O) t.ne_zero
  exact ⟨u, a, Units.ext (by simpa [unifUnit, Units.smul_def, Algebra.smul_def] using e)⟩

theorem exists_scale_le (A B : Lat O K n) : ∃ a : ℕ, A.scale a ≤ B := by
  have (x : Fin n → K) : ∀ᶠ a in Filter.atTop, unif O ^ a • x ∈ B.sub := by
    obtain ⟨t, m⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) K B.sub x (by simp [B.isLattice.span_eq_top])
    obtain ⟨a, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero t) (irreducible_unif O)
    filter_upwards [Filter.eventually_ge_atTop a] with b l
    obtain ⟨c, e⟩ := e.dvd.trans (pow_dvd_pow _ l)
    rw [e, mul_comm, mul_smul]
    exact B.sub.smul_mem _ (by rwa [Submodule.span_eq] at m)
  obtain ⟨s, e⟩ := A.isLattice.fg
  obtain ⟨a, h⟩ := (s.eventually_all.2 fun x _ => this x).exists
  refine ⟨a, ?_⟩
  rw [scale_le_iff, le_def, ← e, Submodule.span_le]
  exact fun x m => mem_scale.2 (by simpa [unifUnit, ← map_pow] using h x m)

theorem span_basis (b : Module.Basis (Fin n) O A.sub) : Submodule.span O (.range fun i => (b i).1) = A.sub := by
  have := congr(Submodule.map A.sub.subtype $(b.span_eq))
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this

theorem exists_adapted (A B : Lat O K n) : ∃ (g : GL (Fin n) K) (μ : Fin n → ℤ), g • std O K n = A ∧ g • diag O K μ = B := by
  wlog l : B ≤ A
  · obtain ⟨a, l⟩ := exists_scale_le B A
    obtain ⟨g, μ, p, q⟩ := this _ _ l
    exact ⟨g, fun i => -a + μ i, p, by simp [← scale_diag, smul_scale, q]⟩
  have r (C : Lat O K n) : Module.finrank O C.sub = n := by simpa using Submodule.IsLattice.finrank_of_pi K C.sub
  let e := Submodule.comapSubtypeEquivOfLe (le_def.1 l)
  obtain ⟨b, t, c, h⟩ := (B.sub.comap A.sub.subtype).exists_smith_normal_form_of_rank_eq (Module.finBasisOfFinrankEq O A.sub (r A))
    (by rw [e.finrank_eq, r, r])
  obtain ⟨g, hg⟩ := (Matrix.linearIndependent_cols_iff_isUnit (A := .of fun i j => (b j).1 i)).1 (by
    convert (b.extendOfIsLattice K).linearIndependent; ext; simp)
  have ne (i) : algebraMap O K (t i) ≠ 0 := fun z => c.ne_zero i (Subtype.ext (by simp [h, (by simpa using z : t i = 0)]))
  choose u μ hu using fun i => exists_unit_mul O (.mk0 _ (ne i))
  refine ⟨g, μ, Lat.ext (by rw [sub_smul_std, hg]; exact span_basis b), Lat.ext ?_⟩
  rw [← torus_unit_smul u, diag, ← mul_smul, ← mul_smul, mul_assoc, ← map_mul, sub_smul_std, ← span_basis (c.map e)]
  congr 2
  ext i j
  simp only [Pi.mul_def, ← hu]
  simp [hg, torus_val, e, h, Algebra.smul_def, mul_comm]

instance : MulAction.IsPretransitive (GL (Fin n) K) (Lat O K n) :=
  (MulAction.isPretransitive_iff_base (std O K n)).2 fun A => let ⟨g, _, e, _⟩ := exists_adapted A A; ⟨g, e⟩

theorem scale_anti (h : a ≤ b) : A.scale b ≤ A.scale a := by
  obtain ⟨g, μ, -, rfl⟩ := exists_adapted A A
  simpa [← smul_scale, scale_diag, Pi.le_def] using fun _ => h

end Lat
end RamanujanBound
