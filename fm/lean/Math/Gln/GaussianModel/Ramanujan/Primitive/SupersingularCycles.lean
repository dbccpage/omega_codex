import Gln.GaussianModel.Ramanujan.Cycles.CoveringPieces
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.SmoothComponents
import Gln.GaussianModel.Ramanujan.Primitive.OrbitSums

noncomputable section

namespace RamanujanBound

open Variety
open scoped MatrixGroups

theorem IsSmallLattice.exists_isReps {F : Local} {n : ℕ} (Γ : Subgroup SL(n, F.K)) [h : IsSmallLattice Γ] (i : ℤ) :
    ∃ R, IsReps Γ (fun A : Lat F.O F.K n => A.level = i) R :=
  let ⟨S, c⟩ := h.cocompact i
  RamanujanBound.exists_isReps (fun γ _ e => (Lat.level_sl_smul γ.1).trans e)
    (fun γ A _ e => Subtype.ext <| h.small γ γ.2 A <| (Lat.scale_anti (a := 0) (by simp)).trans (Lat.scale_zero.trans e.symm).le) S
    fun A e => let ⟨γ, m, e⟩ := c A e; ⟨⟨γ, m⟩, e⟩

namespace Tube.Setup.Carrier

variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} (C : 𝔖.Carrier Γ) {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M)
  [IsSmallLattice Γ] {A B A' B' : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)}

open Classical in
def cycle (A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) : M →ₗ[ℂ] C.unif.cover.Test ρ :=
  if A.Window B then C.unif.cover.cyc ρ (C.generic A B) ∘ₗ ρ (Classical.epsilon fun γ => (C.generic A B, γ) ∈ (C.unif.piece A B).pts)⁻¹ else 0

theorem cycle_apply (h : A.Window B) (m : M) :
    C.cycle ρ A B m = C.unif.cover.cyc ρ (C.generic A B) ((C.unif.piece A B).coeff ρ m (C.generic A B)) := by
  simp only [cycle, h]; rfl

theorem cycle_eq_zero (h : ¬A.Window B) : C.cycle ρ A B = 0 := by simp [cycle, h]

theorem generic_mem_base (h : A.Window B) : C.generic A B ∈ (C.unif.piece A B).base :=
  C.unif.base_piece h.scale ▸ (C.generic_le_iff h).1 le_rfl

theorem cycle_smul (γ : Γ) (m : M) : C.cycle ρ (γ.1 • A) (γ.1 • B) (ρ γ m) = C.cycle ρ A B m := by
  have w : (γ.1 • A).Window (γ.1 • B) ↔ A.Window B := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> constructor <;> simp_all [← Lat.sl_smul_scale]
  by_cases h : A.Window B
  swap
  · simp [C.cycle_eq_zero ρ h, C.cycle_eq_zero ρ (w.not.2 h)]
  have e : C.generic (γ.1 • A) (γ.1 • B) = C.generic A B := eq_of_forall_ge_iff fun x => by
    rw [C.generic_le_iff h, C.generic_le_iff (w.2 h), C.unif.image_smul]
  obtain ⟨δ, mem⟩ := C.generic_mem_base h
  rw [C.cycle_apply ρ h, C.cycle_apply ρ (w.2 h), e, ← C.unif.smul_piece, Covering.Piece.coeff_of_mem mem,
    Covering.Piece.coeff_of_mem (γ := γ * δ) (by simpa only [Covering.Piece.mem_smul, inv_mul_cancel_left])]
  simp

theorem cycle_eq_spread (h : A.Window B) (h' : A'.Window B') (a : A ≤ A') (b : B' ≤ B) (m : M) : C.cycle ρ A' B' m =
    C.unif.cover.cyc ρ (C.generic A' B') (C.unif.cover.spread ρ (C.generic A B) ((C.unif.piece A B).coeff ρ m (C.generic A B)) (C.generic A' B')) := by
  obtain ⟨γ, mem⟩ := C.generic_mem_base h
  obtain ⟨δ, mem'⟩ := C.generic_mem_base h'
  have big := C.unif.piece_mono h.scale a b mem'
  have l : C.generic A B ≤ C.generic A' B' := (C.generic_le_iff h).2 (C.unif.base_piece h.scale ▸ ⟨δ, big⟩)
  rw [C.cycle_apply ρ h', Covering.Piece.coeff_of_mem mem, Covering.Piece.coeff_of_mem mem',
    (C.unif.piece A B).unique big ((C.unif.piece A B).spec mem l), Covering.spread, mul_inv_rev, map_mul]
  rfl

end Tube.Setup.Carrier

end RamanujanBound
