import Gln.Results.Clauses.AutomorphicForms.Transfer.Statement
import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer.Global
open Lift Lift.UnitaryBrauerNesbitt
open WeilDeligneTheory (Irred trc IrreducibleCharacters)
variable {G : Type} [Group G] {m : ℕ}

abbrev mat (ρ : G →* U m) : G →* WeilDeligneTheory.Mat m ℂ := (Submonoid.subtype _).comp ρ

theorem isU (ρ : G →* U m) : IsUnitaryMatrixRep (mat ρ) := fun g => by
  show (ρ g).valᴴ = (ρ g⁻¹).val
  rw [map_inv]; rfl

theorem multiplicity_eq (ρ : G →* U m) (ν : G →* ℂ) (hν : ∀ g, ‖ν g‖ = 1) (θ : IrreducibleCharacters ℂ G) (hθ : θ.1 = ν) (M : Multiset (IrreducibleCharacters ℂ G))
    (hM : (M.map fun θ => θ.1).sum = trc (mat ρ)) : Transfer.multiplicity ρ ν = M.count θ := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (Fin m → ℂ), V = ⨅ g, LinearMap.ker ((ρ g).val - ν g • 1).mulVecLin := ⟨_, rfl⟩
  have mem : ∀ v, v ∈ V ↔ ∀ g, (ρ g).val *ᵥ v = ν g • v := fun v => by
    simp only [hV, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  obtain ⟨d, X, hd, x, x1, x2⟩ : ∃ (d : ℕ) (X : Matrix (Fin m) (Fin d) ℂ), d = Module.finrank ℂ V ∧ Xᴴ * X = 1 ∧ (∀ c, X *ᵥ c ∈ V) ∧
      ∀ y ∈ V, X *ᵥ (Xᴴ *ᵥ y) = y := by
    obtain ⟨X, a, b, c, -⟩ := LocalLanglandsTheory.Reps.exists_frame (V.comap (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).toLinearMap)
    exact ⟨_, X, (LinearEquiv.ofSubmodule' (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)) V).finrank_eq, a, b, fun y hy => c (WithLp.toLp 2 y) hy⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : G →* WeilDeligneTheory.Mat d ℂ, ∀ g, σ g = ν g • 1 :=
    ⟨(algebraMap ℂ (WeilDeligneTheory.Mat d ℂ)).toMonoidHom.comp ν, fun g => Algebra.algebraMap_eq_smul_one (ν g)⟩
  have u : IsUnitaryMatrixRep σ := fun g => by
    rw [hσ, hσ, conjTranspose_smul, conjTranspose_one, map_inv, Complex.inv_eq_conj (hν g)]
    rfl
  obtain ⟨b, W, τ, w, o, -, -, t, j, e⟩ := split (isU ρ) u x fun g => by
    rw [hσ, Matrix.mul_smul, Matrix.mul_one, ext_iff_mulVec]
    intro c
    rw [← mulVec_mulVec, smul_mulVec]
    exact (mem _).1 (x1 c) g
  obtain ⟨N, n1, n2⟩ := dec b τ t
  have eM : M = Multiset.replicate d θ + N := WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := G)) (hM.trans (by
    show _ = (Multiset.map (fun θ : IrreducibleCharacters ℂ G => θ.1) _).sum
    rw [Multiset.map_add, Multiset.sum_add, n1, e, Multiset.map_replicate, Multiset.sum_replicate, hθ]
    congr 1
    funext g
    simp [trc, hσ, mul_comm]))
  have no : θ ∉ N := fun c => by
    obtain ⟨a, s, Y, -, -, s1, y, i⟩ := n2 θ c
    rw [hθ] at s1
    obtain rfl : a = 1 := by
      have := congrFun s1 1
      rw [tr_one, map_one] at this
      exact_mod_cast this.symm
    have s2 : ∀ g, s g = ν g • 1 := fun g => by
      ext p q
      obtain rfl : p = 0 := Subsingleton.elim _ _
      obtain rfl : q = 0 := Subsingleton.elim _ _
      rw [congrFun s1 g]
      simp [trc, trace_fin_one]
    have z : W * Y = 0 := by
      rw [ext_iff_mulVec]
      intro c
      have := x2 ((W * Y) *ᵥ c) ((mem _).2 fun g => by
        have k : (ρ g).val * W = W * τ g := j g
        rw [mulVec_mulVec, ← Matrix.mul_assoc, k, Matrix.mul_assoc, i, s2, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, smul_mulVec])
      rw [← this, mulVec_mulVec _ Xᴴ, ← Matrix.mul_assoc, o, Matrix.zero_mul, zero_mulVec, zero_mulVec, mulVec_zero]
    have z' : Y = 0 := by rw [← Matrix.one_mul Y, ← w, Matrix.mul_assoc, z, Matrix.mul_zero]
    rw [z', Matrix.mul_zero] at y
    simpa using congrFun (congrFun y 0) 0
  rw [eM, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.2 no, add_zero, hd, hV]
  rfl

def bar (m : ℕ) : U m →* U m := MonoidHom.mk' (fun a => ⟨(a⁻¹).valᵀ, mem_unitaryGroup_iff.2 (by
    show (a⁻¹).valᵀ * (a⁻¹).valᴴᵀ = 1
    rw [← transpose_mul, show (a⁻¹).valᴴ * (a⁻¹).val = 1 from (a⁻¹).2.1, transpose_one])⟩) fun a b => Subtype.ext (by
  show ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul])

theorem bar_cont (m : ℕ) : Continuous (bar m) := ((continuous_subtype_val.comp continuous_inv).matrix_transpose).subtype_mk _

theorem bar_trace (a : U m) : (bar m a).val.trace = starRingEnd ℂ a.val.trace := by
  show a.valᴴᵀ.trace = _
  rw [trace_transpose, trace_conjTranspose]
  rfl

end MainClauses.ArithmeticGeometry.Transfer.Global
