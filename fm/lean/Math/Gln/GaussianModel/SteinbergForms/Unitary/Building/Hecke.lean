import Gln.GaussianModel.SteinbergForms.Unitary.Building.ChambersOnWall
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Defs

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset
open SteinbergForms.Hs (stab)
open scoped MatrixGroups

def periods {H α : Type} [Group H] (φ : H → α) : Subgroup H where
  carrier := {x | ∀ h, φ (h * x) = φ h}
  one_mem' := by simp
  mul_mem' p q h := by rw [← mul_assoc, q, p]
  inv_mem' p h := by rw [← p, inv_mul_cancel_right]

theorem periods_comp {H α β : Type} [Group H] (f : α → β) (φ : H → α) : periods φ ≤ periods fun h => f (φ h) := fun _ p h => congrArg f (p h)

variable [Base] {J E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

variable (J) in
abbrev ChamberTranslates := J → SL(n, ℚ_[ℓ])

abbrev next (s : J × Fin n) : J × Fin n := (s.1, s.2 + 1)

variable {S : Set (J × Fin n)} {r s : J × Fin n} {φ : ChamberTranslates J → E}

theorem isOpen_stabs [Finite J] (S : Set (J × Fin n)) : IsOpen (faceStabiliser S : Set (ChamberTranslates J)) := by
  simp only [faceStabiliser, Subgroup.coe_iInf]
  exact S.toFinite.isOpen_biInter fun s _ => (Hs.isOpen_stab s.2).preimage (f := fun x : ChamberTranslates J => x s.1) (continuous_apply s.1)

variable [DecidableEq J]

theorem single_mem {j : J} {x} (h : ∀ k, (j, k) ∈ S → x ∈ stab k) : (Pi.mulSingle j x : ChamberTranslates J) ∈ faceStabiliser S := mem_faceStabiliser.2 fun i k s => by
  obtain rfl | e := eq_or_ne i j
  exacts [by simpa using h k s, by simp [e]]

def step (s : J × Fin n) (t : Option (ZMod ℓ)) : ChamberTranslates J := Pi.mulSingle s.1 (wallChamber s.2 t)

theorem step_mem (h : next s ∉ S) (t) : step s t ∈ faceStabiliser S := single_mem fun k p => wallChamber_mem t k (by rintro rfl; exact h p)

theorem stabs_le [Finite J] {W : Subgroup (ChamberTranslates J)} (base : faceStabiliser .univ ≤ W) (h : ∀ s t, next s ∉ S → step s t ∈ W) : faceStabiliser S ≤ W := fun x p =>
  Subgroup.pi_mem_of_mulSingle_mem x fun j => mem_of_wallChamber_mem (W := W.comap (MonoidHom.mulSingle (fun _ => SL(n, ℚ_[ℓ])) j)) (S := {k | (j, k) ∈ S})
    (fun _ p => base (single_mem fun k _ => p k)) (fun k => h (j, k)) (mem_faceStabiliser.1 p j)

def mean (s : J × Fin n) : Module.End ℝ (ChamberTranslates J → E) := (ℓ + 1 : ℝ)⁻¹ • ∑ t, LinearMap.funLeft ℝ E (· * step s t)

theorem mean_apply (s) (φ : ChamberTranslates J → E) (h) : mean s φ h = (ℓ + 1 : ℝ)⁻¹ • ∑ t, φ (h * step s t) := by
  simp [mean, -Fintype.sum_option]

theorem map_mean (L : E →ₗ[ℝ] E') (s) (φ : ChamberTranslates J → E) (h) : mean s (fun h => L (φ h)) h = L (mean s φ h) := by
  simp only [mean_apply, map_smul, map_sum]

theorem sum_option_zmod_const (x : E) : ∑ _ : Option (ZMod ℓ), x = (ℓ + 1 : ℝ) • x := by simp [← Nat.cast_smul_eq_nsmul ℝ]

theorem periods_mean (level : faceStabiliser .univ ≤ periods φ) (s) : faceStabiliser {next s}ᶜ ≤ periods (mean s φ) := fun x p h => by
  have k {x : ChamberTranslates J} (p : x ∈ faceStabiliser {next s}ᶜ) (u) := existsUnique_wallChamber (k := s.2) (x := (wallChamber s.2 u)⁻¹ * x s.1) fun l e =>
    mul_mem (inv_mem (wallChamber_mem u l e)) (mem_faceStabiliser.1 p _ _ (by simpa))
  choose f e _ using k p
  have inj : f.Injective := fun u v q => (k (inv_mem p) (f v)).unique (by simpa [q, mul_assoc] using inv_mem (e u)) (by simpa [mul_assoc] using inv_mem (e v))
  rw [mean_apply, mean_apply, ← inj.bijective_of_finite.sum_comp]
  refine congrArg _ (sum_congr rfl fun u _ => ?_)
  have q := mul_mem (mul_mem (inv_mem (step_mem (s := s) (by simp) u)) p) (step_mem (s := s) (by simp) (f u))
  simpa [mul_assoc] using @level ((step s u)⁻¹ * x * step s (f u)) (mem_faceStabiliser.2 fun j l _ => by
    by_cases z : (j, l) = next s
    · cases z; simpa [step] using e u
    · exact mem_faceStabiliser.1 q j l z) (h * step s u)

theorem step_mem_periods (level : faceStabiliser .univ ≤ periods φ) (s t) : step s t ∈ periods (mean s φ) := periods_mean level s (step_mem (by simp) t)

theorem le_periods [Finite J] (level : faceStabiliser .univ ≤ periods φ) (h : ∀ s, next s ∉ S → mean s φ = φ) : faceStabiliser S ≤ periods φ :=
  stabs_le level fun s t p => h s p ▸ step_mem_periods level s t

theorem mean_comm (h : ∀ t u, Commute (step r t) (step s u)) (φ : ChamberTranslates J → E) : mean r (mean s φ) = mean s (mean r φ) := funext fun x => by
  simp only [mean_apply, ← smul_sum, mul_assoc, (h _ _).eq]; rw [sum_comm]

theorem sum_braid {f : SL(n, ℚ_[ℓ]) → E} (level : ∀ x, (∀ l, x ∈ stab l) → x ∈ periods f) (k) :
    ∑ a : ZMod ℓ, ∑ b : ZMod ℓ, ∑ c : ZMod ℓ, f (turn k a.val * turn (k + 1) b.val * turn k c.val) =
      ∑ a : ZMod ℓ, ∑ b : ZMod ℓ, ∑ c : ZMod ℓ, f (turn (k + 1) a.val * turn k b.val * turn (k + 1) c.val) := by
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => .trans (sum_congr rfl fun a _ => Fintype.sum_equiv (.subLeft (a * c)) _ _ fun b => ?_) sum_comm
  obtain ⟨x, p, e⟩ := turn_turn k (r := (a * c - b).val) (s := a.val * c.val - b.val) (by simp) a.val
  rw [turn_braid, mul_assoc, ← e, ← mul_assoc, level x p, mul_assoc]; rfl

structure IsModule (N : Submodule ℝ (ChamberTranslates J → E)) : Prop where
  level : ∀ φ ∈ N, faceStabiliser .univ ≤ periods φ
  stable (s : J × Fin n) : ∀ φ ∈ N, mean s φ ∈ N

structure IsInner {K : Type} (e : K → Module.End ℝ E) (B : LinearMap.BilinForm ℝ E) : Prop where
  symm (x y) : B x y = B y x
  nonneg (x) : 0 ≤ B x x
  adjoint (k x y) : B (e k x) y = B x (e k y)

omit [Base] in
theorem exists_definite [FiniteDimensional ℝ E] {K : Type} {e : K → Module.End ℝ E} (h : ∀ x ≠ 0, ∃ B, IsInner e B ∧ B x x ≠ 0) :
    ∃ B, IsInner e B ∧ ∀ x ≠ 0, 0 < B x x := by
  have ker {B} (h : IsInner e B) (x) : x ∈ B.ker ↔ B x x = 0 := (B.apply_apply_same_eq_zero_iff h.nonneg ⟨h.symm⟩).symm
  obtain ⟨B, p, least⟩ := exists_minimalFor_of_wellFoundedLT (IsInner e) (·.ker) ⟨0, by simp, by simp, by simp⟩
  refine ⟨B, p, fun x z => (p.nonneg x).lt_of_ne' fun zero => ?_⟩
  obtain ⟨C, q, z⟩ := h x z
  have s : IsInner e (B + C) := ⟨fun x y => congr($(p.symm x y) + $(q.symm x y)), fun x => add_nonneg (p.nonneg x) (q.nonneg x), by simp [p.adjoint, q.adjoint]⟩
  have k (x) := (ker s x).trans (add_eq_zero_iff_of_nonneg (p.nonneg x) (q.nonneg x))
  exact z ((k x).1 (least s (fun y h => (ker p y).2 ((k y).1 h).1) ((ker p x).2 zero))).2

namespace IsModule

variable {N : Submodule ℝ (ChamberTranslates J → E)} (h : IsModule N)

def op (s : J × Fin n) : Module.End ℝ N := (mean s).restrict (h.stable s)

@[simp] theorem op_val (s φ) : (h.op s φ).1 = mean s φ.1 := rfl

theorem op_op (s φ) : h.op s (h.op s φ) = h.op s φ := by
  ext x
  rw [op_val, mean_apply, op_val, sum_congr rfl fun t _ => step_mem_periods (h.level _ φ.2) s t x, sum_option_zmod_const, inv_smul_smul₀ (by positivity)]

theorem op_comm (c : ∀ t u, Commute (step r t) (step s u)) : Commute (h.op r) (h.op s) := LinearMap.ext fun _ => Subtype.ext (mean_comm c _)

theorem isHecke [FiniteDimensional ℝ N] {j : J} (inner : ∀ x ≠ 0, ∃ B, IsInner (fun k => h.op (j, k)) B ∧ B x x ≠ 0)
    (free : ∀ x, (∀ k, h.op (j, k) x = x) → x = 0) : IsHecke ℓ fun k => h.op (j, k - 1) where
  one_lt := (Fact.out : Nat.Prime ℓ).one_lt
  two_le := two_le_m
  finite := ‹_›
  idem _ := LinearMap.ext (h.op_op _)
  comm {k l} p q := by
    obtain rfl | e := eq_or_ne k l
    · exact .refl _
    refine h.op_comm fun t u => Commute.map ?_ (MonoidHom.mulSingle (fun _ => SL(n, ℚ_[ℓ])) j)
    cases t; · exact .one_left _
    cases u; · exact .one_right _
    exact turn_comm (by simpa) (by simpa [sub_eq_iff_eq_add]) (by simpa [sub_eq_iff_eq_add]) ..
  braid k := LinearMap.ext fun φ => by
    rw [add_sub_right_comm]; generalize k - 1 = k
    let T (k) (φ : N) := (ℓ + 1 : ℝ) • h.op (j, k) φ - φ
    have p : (ℓ + 1 : ℝ) ≠ 0 := by positivity
    have val (k φ x) : (T k φ).1 x = ∑ t : ZMod ℓ, φ.1 (x * Pi.mulSingle j (turn k t.val)) := by simp [T, mean_apply, p, step, wallChamber]
    have e : T k (T (k + 1) (T k φ)) = T (k + 1) (T k (T (k + 1) φ)) := by
      ext x
      have e := sum_braid (f := fun y => φ.1 (x * (Pi.mulSingle j y : ChamberTranslates J))) (fun y p z => by
        dsimp only; rw [Pi.mulSingle_mul, ← mul_assoc]; exact h.level _ φ.2 (single_mem (j := j) fun l _ => p l) _) k
      simp only [val]; simp only [Pi.mulSingle_mul, ← mul_assoc] at e; exact e
    refine smul_right_injective _ p ?_
    simp only [T, map_sub, map_smul, op_op, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at e ⊢
    linear_combination (norm := module) e
  inner := let ⟨B, p, q⟩ := exists_definite inner; ⟨B, p.symm, q, fun _ => p.adjoint _⟩
  free e := free _ fun k => by simpa using e (k + 1)

end IsModule

end SteinbergForms.Unitary.Building
