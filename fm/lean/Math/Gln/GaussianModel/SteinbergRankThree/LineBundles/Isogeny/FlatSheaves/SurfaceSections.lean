import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.FlatLine
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open scoped UpperHalfPlane
variable {S M α β ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Fintype α] [Fintype β] [Fintype ι] {d d' : ℤ} {a c c' : ℂ} {φ : ℂ → M}
  {Φ : ℂ → ℂ → M} {A B : Submodule S (ℂ → M)} {f f' : Bool} {s t : ι → ℤ}

theorem flip_mem (m : Φ ∈ plane A B) : (fun z y => Φ y z) ∈ plane B A := And.symm m

theorem realDim_plane_comm [HasDim S] (A B : Submodule S (ℂ → M)) : realDim (plane A B) = realDim (plane B A) := by
  let f : (ℂ → ℂ → M) →ₗ[S] ℂ → ℂ → M := ⟨⟨flip, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← realDim_map_of_injective (f := f) fun _ _ => congrArg flip]
  exact congrArg _ (le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => flip_mem) fun _ m => ⟨_, flip_mem m, rfl⟩)

namespace Compatible

theorem symm (h : Compatible f s f' t) : Compatible f' t f s := by
  simpa only [Compatible, eq_comm (a := f), LinearIndependent.pair_symm_iff (x := s), dotProduct_comm s, and_left_comm] using h

theorem left (h : Compatible f s f' t) : s ≠ 0 := by unfold Compatible at h; split at h; exacts [h.ne_zero 0, h.1]

theorem right (h : Compatible f s f' t) : t ≠ 0 := h.symm.left

theorem same (h : LinearIndependent ℤ ![s, t]) : Compatible f s f t := by simpa [Compatible]

theorem mixed (h : f ≠ f') (a : s ≠ 0) (b : t ≠ 0) (e : s ⬝ᵥ t = 0) : Compatible f s f' t := by simp [Compatible, *]

theorem of_dot {v : ι → ℤ} (h : s ≠ 0) (a : s ⬝ᵥ v = 0) (b : t ⬝ᵥ v ≠ 0) : Compatible f s f t :=
  same <| LinearIndependent.pair_iff.2 fun m n e => by
    obtain rfl : n = 0 := by simpa [-zsmul_eq_mul, a, b] using congrArg (· ⬝ᵥ v) e
    simpa [-zsmul_eq_mul, h] using e

end Compatible

variable [Module ℂ M] [Algebra ℂ S] [IsScalarTower ℂ S M]

namespace IsFlat
variable {τ : ℍ} {Γ : Line S M} (h : IsFlat τ Γ) {g : ℂ → ℂ} {y : α → ℂ}
include h

omit [Algebra ℂ S] [IsScalarTower ℂ S M] in
theorem plane_shift (m : Φ ∈ plane (Γ d c) B) (a : ℂ) : (fun y => Φ (y + a)) ∈ plane (Γ d (c + d * a)) B := ⟨fun z => h.shift (m.1 z) a, fun _ => m.2 _⟩

theorem plane_mul (p : g ∈ Sec τ d' c') (m : Φ ∈ plane (Γ d c) B) : (fun y => g y • Φ y) ∈ plane (Γ (d + d') (c + c')) B :=
  ⟨fun z => h.mul p (m.1 z), fun y => B.smul_of_tower_mem _ (m.2 y)⟩

theorem plane_pad (m : Φ ∈ plane (Γ d c) B) (l : d + 2 ≤ d') (c' a : ℂ) : ∃ Ψ ∈ plane (Γ d' c') B, Ψ a = Φ 0 := by
  obtain ⟨g, p, e⟩ := Sec.exists_eq_one τ (d := d' - d) (by omega) (c' - (c + d * -a)) a
  exact ⟨fun y => g y • Φ (y + -a), by simpa only [add_sub_cancel] using h.plane_mul p (h.plane_shift m (-a)), by simp [e]⟩

omit [Algebra ℂ S] [IsScalarTower ℂ S M] in
theorem plane_eq_zero (m : Φ ∈ plane (Γ d c) B) (ap : Apart τ y) (l : d ≤ Fintype.card α) (e : ∀ i, Φ (y i) = 0) : Φ = 0 :=
  funext₂ fun x z => congrFun (h.eq_zero (m.1 z) ap l fun i => congrFun (e i) z) x

end IsFlat

namespace Sheaf
variable {τ : Bool → ℍ} (F : Sheaf S M ι τ)

theorem commute (h : Compatible f s f' t) (c y c' z : ℂ) : Commute ((F.Γ f s).T c y) ((F.Γ f' t).T c' z) := by
  ext w
  obtain ⟨Φ, m, rfl⟩ := F.exists_plane h c c' w
  have a (z) := (F.flat f h.left).T_apply (m.1 z)
  have b (y) := (F.flat f' h.right).T_apply (m.2 y)
  simp only [Module.End.mul_apply, a, b]

theorem commute_lagrangeBasis (h : Compatible f s f' t) (c : ℂ) (y : α → ℂ) (i z c') (y' : β → ℂ) (j z') :
    Commute ((F.Γ f s).lag (τ f) c y i z) ((F.Γ f' t).lag (τ f') c' y' j z') := ((F.commute h ..).smul_left _).smul_right _

theorem T_comp_mem (h : Compatible f s f' t) (m : φ ∈ F.Γ f' t d c') (c y : ℂ) : (fun z => (F.Γ f s).T c y (φ z)) ∈ F.Γ f' t d c' :=
  (F.flat f' h.right).map_mem (F.flat f' h.right) _ (fun _ _ => LinearMap.congr_fun (F.commute h ..)) m

theorem lagrangeBasis_comp_mem (h : Compatible f s f' t) (m : φ ∈ F.Γ f' t d c') (c : ℂ) (y : α → ℂ) (j x) :
    (fun z => (F.Γ f s).lag (τ f) c y j x (φ z)) ∈ F.Γ f' t d c' := Submodule.smul_of_tower_mem _ (_ : ℂ) (F.T_comp_mem h m ..)

theorem shear_mem (h : Compatible f s f t) (m : φ ∈ F.Γ f t d c) (a : ℂ) : (fun y => (F.Γ f s).T a y (φ y)) ∈ F.Γ f (s + t) (d + 1) (c + a) := by
  obtain ⟨n, b, g, w, p, rfl⟩ := (F.flat f h.right).exists_sum m
  have z : s + t ≠ 0 := fun e => by simpa using LinearIndependent.pair_iff.1 (by simpa [Compatible] using h) (1 : ℤ) 1 (by simpa using e)
  have k (j) : (fun y z => (F.Γ f s).T a y ((F.Γ f t).T (b j) z (w j))) ∈ plane (F.Γ f s 1 a) (F.Γ f t 1 (b j)) :=
    ⟨fun _ => (F.flat f h.left).T_mem .., F.T_comp_mem h ((F.flat f h.right).T_mem ..) a⟩
  convert sum_mem fun j (_ : j ∈ Finset.univ) => Line.cast (d' := d + 1) (c' := c + a) ((F.flat f z).mul (p j) (F.diagonal h (k j))) (by ring) (by ring)
  simp

end Sheaf
