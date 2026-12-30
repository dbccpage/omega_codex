import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] {S : Finset (Place F)}

variable (B R) in
structure Split (K : Type) [CommRing K] [TopologicalSpace K] where
  val : R →+* K
  mat : (Alg B R) →+* Mat K
  single : Mat K →ₙ+* (Alg B R)
  idem : R
  mat_algebraMap (r) : mat (algebraMap R (Alg B R) r) = algebraMap K _ (val r)
  mat_single (m) : mat (single m) = m
  single_mat (x) : single (mat x) = idem • x
  continuous_mat : Continuous mat
  continuous_single : Continuous single

attribute [simp] Split.mat_algebraMap Split.mat_single
attribute [fun_prop] Split.continuous_mat Split.continuous_single

namespace Split

section
variable {K : Type} [CommRing K] [TopologicalSpace K] (s : Split B R K)

theorem single_mul (m x) : s.single m * x = s.single (m * s.mat x) := by
  rw [← s.mat_single m, ← map_mul, single_mat, single_mat, smul_mul_assoc]

theorem mul_single (x m) : x * s.single m = s.single (s.mat x * m) := by
  rw [← s.mat_single m, ← map_mul, single_mat, single_mat, mul_smul_comm]

@[simp] theorem mat_smul (r : R) (x) : s.mat (r • x) = s.val r • s.mat x := by simp [Algebra.smul_def]
@[simp] theorem trace_mat (x) : (s.mat x).trace = s.val (trd x) := trace_eq_reducedTrace₂ _ _ s.mat_algebraMap x
@[simp] theorem det_mat (x) : (s.mat x).det = s.val (reducedNorm₂ x) := det_eq_reducedNorm₂ _ _ s.mat_algebraMap x

def gl : GL (Fin n) K →* (Alg B R)ˣ :=
  Units.map ⟨⟨fun m => 1 + s.single (m - 1), by simp⟩, fun a b => by
    show 1 + _ = (1 + _) * (1 + _)
    rw [show a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) by noncomm_ring, map_add, map_add, map_mul]
    generalize s.single (a - 1) = x, s.single (b - 1) = y; noncomm_ring⟩

theorem val_gl (m) : (s.gl m).1 = 1 + s.single (m.1 - 1) := rfl

@[simp] theorem val_idem : s.val s.idem = 1 := by simpa using (congrArg (s.mat · 0 0) (s.single_mat 1)).symm

theorem idem_mul_eq {r r' : R} (h : s.val r = s.val r') : s.idem * r = s.idem * r' := by
  nontriviality R
  have : Nontrivial (Alg B R) := (Alg.basis B R).repr.toEquiv.nontrivial
  exact FaithfulSMul.algebraMap_injective R (Alg B R) <| by simp only [map_mul, ← Algebra.smul_def, ← single_mat, mat_algebraMap, h]

@[simp] theorem idem_mul_idem : s.idem * s.idem = s.idem := (s.idem_mul_eq (r' := 1) (by simp)).trans (mul_one _)
@[simp] theorem idem_smul_single (m) : s.idem • s.single m = s.single m := by rw [← single_mat, mat_single]

theorem gl_mem_G (m : SL(n, K)) : s.gl m ∈ NormOneGroup B R := by
  have a := s.idem_mul_eq (r := reducedNorm₂ (s.gl m).1) (r' := 1) (by rw [← det_mat, val_gl, map_add, mat_single]; simp)
  have b : (1 - s.idem) • (s.gl m).1 = (1 - s.idem) • 1 := by
    rw [val_gl, smul_add, sub_smul _ _ (s.single _), idem_smul_single, one_smul, sub_self, add_zero]
  have b := congrArg reducedNorm₂ b
  rw [reducedNorm_smul₂, reducedNorm_smul₂, map_one, (IsIdempotentElem.one_sub s.idem_mul_idem).pow_succ_eq SteinbergForms.m] at b
  exact mem_G.2 (by linear_combination a + b)

def sl : SL(n, K) →* NormOneGroup B R := (s.gl.comp Matrix.SpecialLinearGroup.toGL).codRestrict _ s.gl_mem_G

@[simp] theorem val_sl (m) : (s.sl m).1 = s.gl m := rfl

def glAt : (Alg B R)ˣ →* GL (Fin n) K := Units.map s.mat.toMonoidHom

def slAt : NormOneGroup B R →* SL(n, K) where
  toFun g := ⟨s.mat g.1.1, by simp⟩
  map_one' := Subtype.ext (map_one s.mat)
  map_mul' _ _ := Subtype.ext (map_mul s.mat ..)

@[simp] theorem val_glAt (h) : (s.glAt h).1 = s.mat h := rfl
@[simp] theorem val_slAt (g) : (s.slAt g).1 = s.mat g.1.1 := rfl
@[simp] theorem mat_gl (m) : s.mat (s.gl m) = m := by rw [val_gl, map_add, mat_single]; simp
@[simp] theorem glAt_gl (m) : s.glAt (s.gl m) = m := Units.ext (s.mat_gl m)
@[simp] theorem slAt_sl (m) : s.slAt (s.sl m) = m := Subtype.ext (s.mat_gl m)

theorem conj_gl (h : (Alg B R)ˣ) (m) : h * s.gl m * h⁻¹ = s.gl (s.glAt h * m * (s.glAt h)⁻¹) := Units.ext <| by
  simp only [Units.val_mul, val_gl, mul_add, add_mul, mul_single, single_mul, mul_one, Units.mul_inv, ← map_inv, val_glAt, mul_sub, sub_mul,
    ← map_mul s.mat, map_one]

theorem conj_sl (g : NormOneGroup B R) (m) : g * s.sl m * g⁻¹ = s.sl (s.slAt g * m * (s.slAt g)⁻¹) := Subtype.ext <| (s.conj_gl g m).trans <| by
  rw [val_sl, map_mul Matrix.SpecialLinearGroup.toGL, map_mul Matrix.SpecialLinearGroup.toGL, map_inv Matrix.SpecialLinearGroup.toGL,
    show s.glAt g = (s.slAt g : GL (Fin n) K) from Units.ext rfl]

variable [IsTopologicalRing K] [IsTopologicalRing R]

@[fun_prop] theorem continuous_gl : Continuous s.gl := Units.continuous_map (show Continuous fun m => 1 + s.single (m - 1) by fun_prop)
@[fun_prop] theorem continuous_sl : Continuous s.sl := continuous_induced_rng.2 (s.continuous_gl.comp Matrix.SpecialLinearGroup.continuous_toGL)
@[fun_prop] theorem continuous_glAt : Continuous s.glAt := Units.continuous_map s.continuous_mat

@[fun_prop] theorem continuous_slAt : Continuous s.slAt :=
  continuous_induced_rng.2 (s.continuous_mat.comp (Units.continuous_val.comp continuous_subtype_val))

end

variable {K : Type} [NormedField K] (s : Split B (Away S) K)

def IsAt (v : Place F) : Prop := ∀ r, ‖s.val r‖ = ‖ev v (Away.adele r)‖

def Integral : Prop := ∀ (N : ℕ) m, s.single m ∈ Adelic.lattice B S N ↔ ∀ i j, ‖m i j‖ ≤ ‖(N : K)‖

end Split

end SteinbergForms
