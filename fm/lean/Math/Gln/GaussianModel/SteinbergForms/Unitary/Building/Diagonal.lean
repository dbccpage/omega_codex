import Gln.GaussianModel.SteinbergForms.Unitary.Building.Module
import Gln.GaussianModel.SteinbergForms.Unitary.Building.Units

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset Function
open ExteriorAlgebra (algebraMapInv)
open scoped MatrixGroups

variable [Datum] {ι : Type} (a b : ι)

abbrev Diagonal := Pos Bool (Fin n) → List (Bool → Fin n) → Forms m Bool

theorem diagonal_level : faceStabiliser .univ ≤ periods (diagonal (m := m) id) := fun _ k _ => diagonal_congr fun p s => by
  simpa [ends, mul_smul] using spread_of_faceStabiliser (p := p) (faceStabiliser_anti (Set.subset_univ _) k) s

theorem diagonal_between (h : ChamberTranslates Bool) : diagonal id (fun s => bif s then (h false)⁻¹ * h true else 1) = diagonal id h := by
  rw [← diagonal_smul (h := h) (h false)⁻¹]; congr 1; funext s; cases s <;> simp

theorem exists_compact : ∃ T, IsCompact T ∧ ∀ h : ChamberTranslates Bool, diagonal id h ≠ 0 → (h false)⁻¹ * h true ∈ T :=
  (exists_ratio_le m (ℓ ^ 16)).imp fun _ => .imp_right fun k h z => k _ _ (Hs.over_pt _).mem_region _ (Hs.over_pt _).mem_region <| by
    simpa [ratioAt, ends] using mt (diagonal_eq_zero (p := fun _ => .vertex 0)) ((diagonal_between h).trans_ne z)

theorem finite_diagonal : (Set.range (diagonal (m := m) id)).Finite := by
  obtain ⟨T, t, k⟩ := exists_compact
  refine (((finite_cosets (isOpen_stabs .univ) (t.image (f := fun x s => bif s then x else 1) (continuous_pi (Bool.rec continuous_const continuous_id)))).image
    fun q => diagonal id q.out).insert 0).subset (Set.range_subset_iff.2 fun h => or_iff_not_imp_left.2 fun z => ⟨_, ⟨_, ⟨_, k h z, rfl⟩, rfl⟩, ?_⟩)
  obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul (faceStabiliser .univ) fun s => bif s then (h false)⁻¹ * h true else 1
  simp only [e, diagonal_level x.2 _, diagonal_between]

def diagonals (h : ChamberTranslates (ι × Fin 2)) (i : Fin 2) : Diagonal := diagonal id (h ∘ halves a b i)

def values : Set (Fin 2 → Diagonal) := {d ∈ Set.range (diagonals a b) | ∀ i, d i ≠ 0}

instance : Fintype (values a b) := ((Set.Finite.pi' fun _ : Fin 2 => finite_diagonal).subset (t := values a b) fun _ ⟨⟨_, e⟩, _⟩ i => ⟨_, congrFun e i⟩).fintype

open Classical in
def cell (d : values a b) : locals a b := by
  refine ⟨fun h => if d.1 = diagonals a b h then 1 else 0, fun x k h => ?_, fun y h => ?_, ?_⟩
  · have e : diagonals a b (h * x) = diagonals a b h := funext fun i =>
      diagonal_level (x := x ∘ halves a b i) (mem_faceStabiliser.2 fun _ _ _ => mem_faceStabiliser.1 k _ _ trivial) (h ∘ halves a b i)
    simp only [e]
  · have e : diagonals a b (y ∘ Prod.snd * h) = diagonals a b h := funext fun i => diagonal_smul (h := h ∘ halves a b i) (y i)
    simp only [e]
  obtain ⟨T, t, k⟩ := exists_compact
  exact ⟨_, isCompact_univ_pi fun _ => t, fun h z => ite_eq_right_iff.2 fun e => (z fun i _ => k (h ∘ halves a b i) ((congrFun e i).symm.trans_ne (d.2.2 i))).elim⟩

theorem sum_cell (ν : (Fin 2 → Diagonal) → ℝ) (z : ∀ d i, d i = 0 → ν d = 0) (h) : (∑ d : values a b, ν d • cell a b d).1 h = ν (diagonals a b h) := by
  classical
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, cell, smul_eq_mul, mul_boole]
  by_cases! k : ∀ i, diagonals a b h i ≠ 0
  · rw [Fintype.sum_eq_single (⟨_, ⟨h, rfl⟩, k⟩ : values a b) fun _ z => ite_eq_right_iff.2 fun e => (z (Subtype.ext e)).elim]; simp
  · replace z := k.elim (z _)
    exact (sum_eq_zero fun d _ => ite_eq_right_iff.2 fun e => e ▸ z).trans z.symm

theorem graphClass_eq [DecidableEq ι] (ne : a ≠ b) (γ : Γ) (p v) :
    algebraMapInv (graphClass a b γ p [v]) = ∏ i, algebraMapInv (diagonals a b (mats (Pi.mulSingle a γ)) i (p ∘ halves a b i) [v ∘ halves a b i]) := by
  have e (i) : mats (Pi.mulSingle a γ) ∘ halves a b i = chambers γ i := funext fun s => by cases s <;> simp [mats_apply, halves, chambers, ne.symm]
  have k (i) : algebraMapInv (diagonals a b (mats (Pi.mulSingle a γ)) i (p ∘ halves a b i) [v ∘ halves a b i]) = algebraMapInv (diagonal (halves a b i) (chambers γ i) p [v]) := by
    rw [diagonals, e, diagonal_single, diagonal_single, AlgHom.commutes, AlgHom.commutes]; rfl
  simp [k, graphClass, cup]

theorem mean_cell [DecidableEq ι] (ne : a ≠ b) {i j} (z : i ≠ j) (μ : Diagonal → ℝ) {p : Pos Bool (Fin n)} {l s} (out : next s ∉ p.face ∪ hull l) (L : Module.Dual ℝ (Forms m Bool)) :
    isModule_locals.op (halves a b i s.1, s.2) (∑ d : values a b, (L (d.1 i p l) * μ (d.1 j)) • cell a b d) =
      ∑ d : values a b, (L (ExteriorAlgebra.map (pull ℓ (next s)) (d.1 i p l)) * μ (d.1 j)) • cell a b d := by
  classical
  have val (L : Module.Dual ℝ (Forms m Bool)) (h) :
      (∑ d : values a b, (L (d.1 i p l) * μ (d.1 j)) • cell a b d).1 h = L (diagonals a b h i p l) * update μ 0 0 (diagonals a b h j) := by
    simpa only [fun d : values a b => update_of_ne (d.2.2 j) 0 μ] using sum_cell a b (fun d => L (d i p l) * update μ 0 0 (d j))
      (fun d k e => by obtain rfl | rfl : k = i ∨ k = j := (by omega) <;> simp [e]) h
  refine Subtype.ext (funext fun h => .trans ?_ (val (L ∘ₗ (ExteriorAlgebra.map _).toLinearMap) h).symm)
  obtain ⟨M, fits⟩ := (eventually_fits m (id : Bool → Bool)).exists
  have k := congrArg L (mean_glued ((isClass_diagonal (by simp) fits (h ∘ halves a b i)).glued p l) out)
  have e (t) : diagonals a b (h * step (halves a b i s.1, s.2) t) j = diagonals a b h j := congrArg (diagonal id) (funext fun _ => by simp [step, halves, z.symm])
  have f (t) : diagonals a b (h * step (halves a b i s.1, s.2) t) i = diagonal id fun r => h (halves a b i r) * step s t r :=
    congrArg (diagonal id) (funext fun r => by obtain ⟨_ | _, _⟩ := s <;> cases r <;> simp [step, halves, ne, ne.symm])
  simp only [Pi.inv_apply, inv_inv, Pi.one_apply, inv_one, mul_one, map_smul, map_sum] at k
  simp only [IsModule.op_val, mean_apply, val, e, f, ← sum_mul, ← smul_mul_assoc]
  exact congrArg (· * _) k

end SteinbergForms.Unitary.Building
