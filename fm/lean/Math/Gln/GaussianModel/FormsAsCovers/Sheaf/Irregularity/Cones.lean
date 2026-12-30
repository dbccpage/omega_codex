import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.Resolution
import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.CoordinateAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand Grand.GradedComplexes Blur.Letters ZeroObject Filter Topology
open scoped ModuleCat.Algebra

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r)
  {e b l : ℕ} {C η : ℝ}

section
variable {R : Type} [Ring R] [BigLength R] {M : GradedModule₂ 𝒜 R}

def NearlyRegular (b : ℕ) (M : GradedModule₂ 𝒜 R) (η : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc (-(r + 2) : ℤ) b, defect 𝔸 M (a • 𝔸.h) ((a + 1) • 𝔸.h) ((a + 1 + 1) • 𝔸.h) ≤ .ofReal η

variable {𝔸} in
theorem NearlyRegular.of_good (h : ∀ n : ℤ, -(2 * r + 2) ≤ n → 𝔸.Good M (n • 𝔸.h)) : NearlyRegular 𝔸 b M η := fun a m => by
  have := kos_exact (𝔸 := 𝔸) (M := M) (g := (-(2 * r + 2) : ℤ) • 𝔸.h) (n := a + (2 * r + 2)) (a := a • 𝔸.h) (b := (a + 1) • 𝔸.h) (c := (a + 1 + 1) • 𝔸.h)
    (fun n => by rw [← natCast_zsmul, ← add_smul]; exact h _ (by omega)) (by have := Finset.mem_Icc.1 m; omega) (by module) (by module) (by module)
  simp [defect, this.linearMap_ker_eq]

theorem Heights.cone {P P' φ} (h : Heights (R := R) (rayCoords (pad 𝔸)).cone.axes P' φ b l C) (mem : ∀ {M}, P M → P' ((coneF (pad 𝔸) R).obj M)) :
    Heights 𝔸 P (fun k M => φ k ((coneF (pad 𝔸) R).obj M)) b l (C * (b + 1 : ℕ)) :=
  h.pull _ (fun t => shortExact_window (ray_stable (pad 𝔸)) (t.map_of_exact ((rayHom (pad 𝔸)).res R))) mem
    (fun h => IsRegular.cone (𝔸 := pad 𝔸) (fun d => good_pad (h d)) rfl) fun h => IsNear.cone (𝔸 := pad 𝔸) ⟨h.1, h.2⟩

variable {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] in
def Tied (𝔸' : Axes 𝒜' r) (P : GradedModule₂ 𝒜' R → Prop) (irr : GradedModule₂ 𝒜 R → ℝ) (b l : ℕ) (C : ℝ) : Prop :=
  ∃ φ, Heights 𝔸' P φ b l C ∧ ∀ M N, SameRay 𝔸 𝔸' M N → irr M ≤ φ 0 N

end

theorem high_shift_zero {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] (σ : Stability D) (A : D) : high σ (A⟦((0 : ℕ) : ℤ)⟧) = high σ A := high_iso _ ((shiftFunctorZero _ ℤ).app A)

theorem exists_tied_of_noSocle [FineAxes 𝔸] (e : ℕ) : ∃ b C c, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ o : Rounding (R := R) 𝔸 (fun M => Blur.Letters.IsFinite M ∧ NoSocle (pad 𝔸) M) e b C,
      ∀ {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] (𝔸' : Axes 𝒜' r),
        Tied 𝔸 𝔸' (fun M => Blur.Letters.IsFinite M ∧ NoSocle (pad 𝔸') M) o.irr b (r + 1) c := by
  have := fineAxes_cone (𝔸 := pad 𝔸) rfl
  obtain ⟨v, ex⟩ := eventually_standard (rayCoords (pad 𝔸)).cone.axes {-(e • 1)}
  obtain ⟨s, l, b₀⟩ : ∃ s : Scale (r + 1), v ≤ s.v ∧ s.b₀ = 0 := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, le_rfl, rfl⟩
  obtain ⟨c, back⟩ := exists_rounding_of_cone (pad 𝔸) rfl s.b₁.toNat
  refine ⟨s.b₁.toNat, c * c * (180 * κ * s.C ^ 3), 2 * s.C ^ 2 * (s.b₁.toNat + 1 : ℕ), fun R _ _ _ => ?_⟩
  obtain ⟨σ, st, turns⟩ := ex s l R
  obtain ⟨o, e₁⟩ := nonempty_rounding (e := e) st b₀ ((turns _ (Finset.mem_singleton_self _)).mono (by linarith [s.le, two_le_pi])).below
  obtain ⟨o, e₂⟩ := back (P := fun M => Blur.Letters.IsFinite M ∧ NoSocle (pad 𝔸) M) o fun h => ⟨h.1.cone, fun a l => (h.2.cone rfl (show 0 ≤ a * 1 by omega)).1⟩
  obtain ⟨o, e₃⟩ := o.unpad
  refine ⟨o, fun 𝔸' => ⟨_, (heights_trunc _ R s b₀).cone 𝔸' fun h => ⟨h.1.cone, fun a l => (h.2.cone rfl (show 0 ≤ a * 1 by omega)).1⟩, fun M N h => ?_⟩⟩
  rw [e₃, e₂, e₁, h.pad.cone.irreg_eq]
  rw [high_shift_zero, irreg]

theorem exists_tied [FineAxes 𝔸] (e : ℕ) : ∃ b C c, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ o : Rounding (R := R) 𝔸 Blur.Letters.IsFinite e b C,
    ∀ {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] (𝔸' : Axes 𝒜' r),
      Tied 𝔸 𝔸' Blur.Letters.IsFinite o.irr b (r + 1 + 1) c := by
  have := fineAxes_cone (𝔸 := pad 𝔸) rfl
  obtain ⟨b, C, k, ex⟩ := exists_tied_of_noSocle (rayCoords (pad 𝔸)).cone.axes e
  obtain ⟨c, back⟩ := exists_rounding_of_cone (pad 𝔸) rfl b
  refine ⟨b, c * c * C, k * (b + 1 : ℕ), fun R _ _ _ => ?_⟩
  obtain ⟨o, tied⟩ := ex R
  obtain ⟨o, e₁⟩ := back (P := Blur.Letters.IsFinite) o fun h => ⟨h.cone, noSocle_cone rfl _⟩
  obtain ⟨o, e₂⟩ := o.unpad
  refine ⟨o, fun 𝔸' => ?_⟩
  obtain ⟨φ, h, le⟩ := tied (rayCoords (pad 𝔸')).cone.axes
  exact ⟨_, h.cone 𝔸' fun h => ⟨h.cone, noSocle_cone rfl _⟩, fun M N h => by rw [e₂, e₁]; exact le _ _ h.pad.cone⟩

theorem exists_rounding_le [FineAxes 𝔸] (e : ℕ) : ∃ b C c, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ o : Rounding 𝔸 (Blur.Letters.IsFinite (R := R)) e b C, ∀ {M η}, Blur.Letters.IsFinite M → 0 ≤ η → NearlyRegular 𝔸 b M η → o.irr M ≤ c * η := by
  obtain ⟨b, C, c, ex⟩ := exists_tied 𝔸 e
  obtain ⟨k, bound⟩ := exists_heights_le r b (r + 1 + 1)
  refine ⟨b, C, c * k, fun R _ _ _ => (ex R).imp fun o tied M η fin pos h => ?_⟩
  obtain ⟨φ, H, le⟩ := tied (space r)
  rw [mul_assoc]
  exact (le _ _ (sameRay_space 𝔸 M)).trans (bound (by rwa [Nat.zero_add]) (fun _ => fin _) pos fun a p q =>
    (defect_space 𝔸 M a).trans_le (h a (Finset.mem_Icc.2 ⟨by omega, q⟩)))

end FormsAsCovers.Sheaf
