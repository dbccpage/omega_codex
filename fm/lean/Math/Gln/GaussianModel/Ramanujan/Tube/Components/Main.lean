import Gln.GaussianModel.Ramanujan.Tube.Components.TangentSpace
import Gln.GaussianModel.Ramanujan.Tube.Components.Derivative
import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Invariants

noncomputable section
namespace RamanujanBound.Tube.Setup
open Matrix
open scoped MatrixGroups DualNumber
variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S]
  [CommRing T] [Algebra 𝔖.k T] [Algebra.FiniteType 𝔖.k T] {I I' : Finset 𝔖.N} (C : 𝔖.Carrier Γ) (P : 𝔖.Part I)

namespace Part

def leftDir (i : 𝔖.N) : 𝔖.Dir → S := i.cases 0 fun i => -Pi.single (.inl i) 1
def rightDir (i : 𝔖.N) : 𝔖.Dir → S := i.cases 0 fun i => -Pi.single (.inr i) 1

def volume (w : 𝔖.Frames I S) : Sˣ := w.B.det / w.A.det

omit [Algebra.FiniteType 𝔖.k S] [Algebra.FiniteType 𝔖.k T] in
theorem map_volume (a : S →ₐ[𝔖.k] T) (w : 𝔖.Frames I S) : a (volume w).1 = (volume (w.map a.toRingHom)).1 := by
  simp only [volume, Frame.map_A, Frame.map_B, GeneralLinearGroup.map_det, ← map_div]; rfl

open Leg Gauge in
theorem exists_change {w w' : 𝔖.Frames I 𝔖.k} (same : w.Same w') : ∃ h : 𝔖.Gauge 𝔖.k, P.display w = h • P.display w' ∧
    (volume w').1 = w.factor w' ^ (𝔖.m + 1) * volume w * char h ∧
      (∀ i j : Fin 𝔖.m, i.succ ∈ I → tangent h (.inl i) (.inl j) = if j.succ ∈ I then (w.A⁻¹ * w'.A).1 i.succ j.succ / (w.A⁻¹ * w'.A).1 0 0 else 0) ∧
      ∀ i j : Fin 𝔖.m, i.succ ∉ I → tangent h (.inr i) (.inr j) = if j.succ ∈ I then 0 else (w.B⁻¹ * w'.B).1 0 0 * (w'.B⁻¹ * w.B).1 j.succ i.succ := by
  obtain ⟨h, e, a, b⟩ := P.exists_gauge same
  have u : (down (lin₀ h⁻¹)).1 0 0 = ((down (lin₀ h)).1 0 0)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    simpa [-map_inv, -inv_mul_cancel, mul_apply, Fin.sum_univ_succ] using congr(Witt.res (lin₀ $(inv_mul_cancel h) 0 0))
  have v : (down (lin₁ h⁻¹)).1 0 0 = ((down (lin₁ h)).1 0 0)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    simpa [-map_inv, -inv_mul_cancel, mul_apply, Fin.sum_univ_succ] using congr(Witt.res (lin₁ $(inv_mul_cancel h) 0 0))
  refine ⟨h, e, ?_, fun i j m => ?_, fun i j m => ?_⟩
  · have c : (char h).1 = ((down (lin₁ h⁻¹)).1 0 0 * (down (lin₀ h)).1 0 0) ^ (𝔖.m + 1) * ((down (lin₁ h)).1.det * (down (lin₀ h))⁻¹.1.det) :=
      Hasse.char_eq h
    have n := (char h).ne_zero
    rw [v, a.apply .rfl, b.apply .rfl, b.det, a.inv.det, inv_mul_eq_div, ← inv_div, ← Frame.factor, inv_pow] at c
    rw [c] at n ⊢
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul n)), one_mul]
    simp only [← GeneralLinearGroup.val_det_apply, ← Units.val_mul, volume, map_mul, map_inv]
    have := w.A.det.ne_zero; have := w.B.det.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]; field_simp
  · change (down (lin₀ h)).1 i.succ j.succ * (down (lin₀ h⁻¹)).1 0 0 = _
    split_ifs with n
    exacts [by rw [u, a.apply (iff_of_true m n), a.apply .rfl, div_eq_mul_inv], by rw [a.zero m n, zero_mul]]
  · change (down (lin₁ h)).1 0 0 * (down (lin₁ h))⁻¹.1 j.succ i.succ = _
    split_ifs with n
    exacts [by rw [b.inv.zero (by simpa) (by simpa), mul_zero], by rw [b.apply .rfl, b.inv.apply (by simp [m, n]), _root_.mul_inv_rev, inv_inv]]

end Part

namespace Carrier
open Setup.Part

def val (w : 𝔖.Frames I S) : C.X.A →ₐ[𝔖.k] S := C.scale (volume w) (C.ev (P.display w))

def left (w : 𝔖.Frames I S) (i : 𝔖.N) : C.X.A →ₗ[𝔖.k] S := C.der (P.display w) (volume w) (leftDir i)

def right (w : 𝔖.Frames I S) (i : 𝔖.N) : C.X.A →ₗ[𝔖.k] S := C.der (P.display w) (volume w) (rightDir i)

section
variable (a : S →ₐ[𝔖.k] T) (w : 𝔖.Frames I S) (i : 𝔖.N) (f g : C.X.A)

theorem val_map : C.val P (w.map a.toRingHom) f = a (C.val P w f) := C.map_scale a (map_volume a w) (fun _ => by rw [display_map, C.ev_map]) f
theorem left_map : C.left P (w.map a.toRingHom) i f = a (C.left P w i f) := by
  rw [left, left, ← C.der_map _ _ _ f a (map_volume a w), display_map]; congr 2
  ext; cases i using Fin.cases <;> simp [leftDir, Pi.single_apply]
theorem right_map : C.right P (w.map a.toRingHom) i f = a (C.right P w i f) := by
  rw [right, right, ← C.der_map _ _ _ f a (map_volume a w), display_map]; congr 2
  ext; cases i using Fin.cases <;> simp [rightDir, Pi.single_apply]
@[simp] theorem left_zero : C.left P w 0 f = 0 := C.der_zero ..
@[simp] theorem right_zero : C.right P w 0 f = 0 := C.der_zero ..
theorem left_mul : C.left P w i (f * g) = C.val P w f * C.left P w i g + C.val P w g * C.left P w i f := C.der_mul ..
theorem right_mul : C.right P w i (f * g) = C.val P w f * C.right P w i g + C.val P w g * C.right P w i f := C.der_mul ..

theorem meet (P' : 𝔖.Part I') (w' : 𝔖.Frames I' S) (A : w'.A = w.A) (B : w'.B = w.B) (splits : ∀ t, (t ∈ I ↔ t ∈ I') ∨ w.Splits t)
    (e : ∀ i j, P'.g.1 i j * (if j ∈ I then (unifUnit 𝔖.F.O 𝔖.F.K).1 else 1) = P.g.1 i j * if j ∈ I' then (unifUnit 𝔖.F.O 𝔖.F.K).1 else 1) :
    C.val P' w' = C.val P w ∧ C.left P' w' = C.left P w ∧ C.right P' w' = C.right P w := by
  unfold left right val volume; rw [P.display_meet w P' w' A B splits e, A, B]; exact ⟨rfl, rfl, rfl⟩
end

variable {w w' : 𝔖.Frames I 𝔖.k} (s : C.X.Form) {j : 𝔖.N}

theorem val_apply : C.val P w s.val = (volume w).1 ^ C.weight s.deg * C.ev (P.display w) s.val := by simp [val, C.scale_apply _ _ s.mem]

theorem val_eq_zero : C.val P w s.val = 0 ↔ C.ev (P.display w) s.val = 0 := by simp [val_apply, zpow_ne_zero]

theorem der_eq (v : 𝔖.Dir → 𝔖.k) : C.der (P.display w) (volume w) v s.val =
    -(∑ i, v (.inl i) * C.left P w i.succ s.val + ∑ i, v (.inr i) * C.right P w i.succ s.val) := by rw [der_sum, Fintype.sum_sum_type]; rfl

theorem mem_pt_pair : s.val ∈ (C.unif.pt (P.pair w)).ideal ↔ C.val P w s.val = 0 := (C.mem_pt ..).trans (C.val_eq_zero P s).symm

theorem val_same (h : w.Same w') : C.val P w' s.val = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight s.deg * C.val P w s.val := by
  obtain ⟨h, e, v, -⟩ := P.exists_change h
  simp only [val_apply, e, v, C.ev_smul, mul_zpow, Units.val_zpow_eq_zpow_val, mul_assoc]

theorem independent {u v : 𝔖.N → 𝔖.k}
    (h : ∀ s : C.X.Form, C.val P w s.val = 0 → ∑ i, u i * C.left P w i s.val + ∑ i, v i * C.right P w i s.val = 0) (n : j ≠ 0) :
    u j = 0 ∧ v j = 0 := by
  have := C.separates (P.display w) (Sum.elim (u ·.succ) (v ·.succ)) fun s z => TrivSqZeroExt.ext ((C.fst_along ..).trans z) <| by
    have h := h s ((C.val_eq_zero P s).2 z)
    simp only [Fin.sum_univ_succ, left_zero, right_zero, mul_zero, zero_add] at h
    simpa [h, der_apply, zpow_ne_zero] using C.der_eq P (w := w) s (Sum.elim (u ·.succ) (v ·.succ))
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 n
  exact ⟨congr($this (.inl j)), congr($this (.inr j))⟩

theorem val_tangent (t : 𝔖.Frames I 𝔖.k[ε]) (e : t.map (TrivSqZeroExt.fstHom 𝔖.k 𝔖.k 𝔖.k).toRingHom = w) (z : C.val P w s.val = 0) :
    (C.val P t s.val).snd = ∑ i ∈ Iᶜ, (w.A⁻¹.1 * t.A.1.map TrivSqZeroExt.snd) i 0 * C.left P w i s.val +
      ∑ i ∈ I, (w.B⁻¹.1 * t.B.1.map TrivSqZeroExt.snd) 0 i * C.right P w i s.val := by
  obtain ⟨h, k⟩ := P.exists_tangent t e
  generalize w.A⁻¹.1 * t.A.1.map TrivSqZeroExt.snd = A, w.B⁻¹.1 * t.B.1.map TrivSqZeroExt.snd = B at k ⊢
  have := C.snd_scale s (u := volume w) (t := volume t) k (by rw [← display_map, e]) (by rw [map_volume, e]) ((C.val_eq_zero P s).1 z)
  simp only [val, this, der_eq, ← Fintype.sum_ite_mem Iᶜ, ← Fintype.sum_ite_mem I, Fin.sum_univ_succ]
  simp [add_comm]

theorem der_change (z : C.val P w s.val = 0) {h : 𝔖.Gauge 𝔖.k} {c : 𝔖.k} (e : P.display w = h • P.display w')
    (k : (volume w').1 = c * volume w * Gauge.char h) (v) :
    C.der (P.display w') (volume w') v s.val = c ^ C.weight s.deg * C.der (P.display w) (volume w) (Gauge.tangent h *ᵥ v) s.val := by
  rw [val_eq_zero, e, C.ev_smul, Units.mul_right_eq_zero] at z
  simp only [der_apply, e, C.snd_smul _ _ _ _ z, Units.val_zpow_eq_zpow_val, k, mul_zpow, mul_assoc]

theorem left_same (h : w.Same w') (z : C.val P w s.val = 0) (t : ∀ i ∉ I, C.left P w i s.val = 0) :
    C.left P w' j s.val = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight s.deg *
      if j ∈ I then (∑ i, C.left P w i s.val * (w.A⁻¹ * w'.A).1 i j) / (w.A⁻¹ * w'.A).1 0 0 else 0 := by
  cases j using Fin.cases with | zero => simp [P.zero] | succ j => ?_
  obtain ⟨g, e, v, k, -⟩ := P.exists_change h
  rw [left, C.der_change P s z e v, der_eq, Fin.sum_univ_succ]
  generalize (w.A⁻¹ * w'.A).1 = M at k ⊢
  have (i : Fin 𝔖.m) : Gauge.tangent g (.inl i) (.inl j) * C.left P w i.succ s.val =
      if j.succ ∈ I then C.left P w i.succ s.val * M i.succ j.succ / M 0 0 else 0 := by
    by_cases m : i.succ ∈ I
    · rw [k i j m]; split <;> ring
    · simp [t _ m]
  simp [leftDir, mulVec_neg, this, show ∀ i, Gauge.tangent g (.inr i) (.inl j) = 0 from fun _ => rfl, Finset.sum_div]

theorem right_same (h : w.Same w') (z : C.val P w s.val = 0) (t : ∀ i ∈ I, C.right P w i s.val = 0) :
    C.right P w' j s.val = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight s.deg *
      if j ∈ insert 0 I then 0 else (w.B⁻¹ * w'.B).1 0 0 * ∑ i, (w'.B⁻¹ * w.B).1 j i * C.right P w i s.val := by
  cases j using Fin.cases with | zero => simp | succ j => ?_
  obtain ⟨g, e, v, -, k⟩ := P.exists_change h
  rw [right, C.der_change P s z e v, der_eq, Fin.sum_univ_succ]
  generalize (w.B⁻¹ * w'.B).1 0 0 = c, (w'.B⁻¹ * w.B).1 = M at k ⊢
  have (i : Fin 𝔖.m) : Gauge.tangent g (.inr i) (.inr j) * C.right P w i.succ s.val =
      if j.succ ∈ I then 0 else c * (M j.succ i.succ * C.right P w i.succ s.val) := by
    by_cases m : i.succ ∈ I
    · simp [t _ m]
    · rw [k i j m]; split <;> ring
  simp [rightDir, mulVec_neg, this, show ∀ i, Gauge.tangent g (.inl i) (.inr j) = 0 from fun _ => rfl, Finset.mul_sum]

end Carrier
end RamanujanBound.Tube.Setup
