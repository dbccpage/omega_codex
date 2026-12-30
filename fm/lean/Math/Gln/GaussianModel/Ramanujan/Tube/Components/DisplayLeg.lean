import Gln.GaussianModel.Ramanujan.Tube.Components.BlockMatrices
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Parahoric

noncomputable section
namespace RamanujanBound.Tube.Leg
open Matrix RamanujanBound.Witt
variable {F : Local} {N S T : Type} [Fintype N] [DecidableEq N] [CommRing S] [CommRing T] {ι κ : F.𝔽 →+* S} {ι' κ' : F.𝔽 →+* T} {e : ℕ}
  (s : Step ι κ e) (K : Finset N) (A B : GL N S) (a : GL N (Witt ι))

variable (ι) in
def lift : GL N (Witt ι) := (isUnit_matrix_iff (h := A.1.map (teich ι)).2 A.isUnit).unit

abbrev down : GL N (Witt ι) →* GL N S := GeneralLinearGroup.map res

def change (_ : Step ι κ e) (A B : GL N S) : GL N S := B⁻¹ * .map (frob ι (e + 1)) A

def triangularLift : GL N (Witt κ) := .map s.φ.toRingHom (lift ι A) * (lift κ (change s A B))⁻¹

def sharp (M : Matrix N N (Witt ι)) : Matrix N N (Witt ι) := .of fun i j => if i ∈ K ∧ j ∉ K then ϖ ι * M i j else M i j

def leg : Matrix N N (Witt κ) := sharp K (lift κ (change s A B)).1 * s.conj Kᶜ ((lift ι A)⁻¹ * a).1

@[simp] theorem lift_apply (i j) : (lift ι A).1 i j = teich ι (A.1 i j) := rfl
@[simp] theorem down_lift : down (lift ι A) = A := Units.ext rfl

@[simp] theorem down_triangularLift : down (triangularLift s A B) = B := by
  rw [triangularLift, map_mul, map_inv, down_lift, mul_inv_eq_iff_eq_mul, change, mul_inv_cancel_left]; exact Units.ext rfl

section
variable (s' : Step ι' κ' e) {g : S →+* T} (h : ∀ c, g (ι c) = ι' c) (h' : ∀ c, g (κ c) = κ' c)

theorem map_lift : GeneralLinearGroup.map (Witt.map g h).toRingHom (lift ι A) = lift ι' (.map g A) :=
  Units.ext (Matrix.ext fun _ _ => map_teich g h _)

theorem map_change : GeneralLinearGroup.map g (change s A B) = change s' (.map g A) (.map g B) := by
  rw [change, change, map_mul, map_inv]; congr 1; ext; simp

include h in
theorem map_triangularLift : GeneralLinearGroup.map (Witt.map g h').toRingHom (triangularLift s A B) = triangularLift s' (.map g A) (.map g B) := by
  rw [triangularLift, triangularLift, map_mul, map_inv, map_lift, map_change s A B s', ← map_lift A h]; congr 1; ext; simp [-lift_apply]

theorem map_leg : (leg s K A B a).map (Witt.map g h') = leg s' K (.map g A) (.map g B) (.map (Witt.map g h).toRingHom a) := by
  rw [leg, leg, Matrix.map_mul, s.map_conj s' g h, ← map_change s, ← map_lift A h, ← map_inv, ← map_mul]
  congr 1; ext1 i j; simp [sharp, apply_ite (Witt.map g h')]
end

variable {s K A B a}

theorem lift_mem {t : N} (h : A ∈ splitting S t) : lift ι A ∈ splitting _ t := ⟨h.1.map (map_zero (teich ι)), h.2.map (map_zero (teich ι))⟩

theorem change_mem {t : N} (h : A ∈ splitting S t) (h' : B ∈ splitting S t) : change s A B ∈ splitting _ t :=
  mul_mem (inv_mem h') (map_mem_splitting _ h)

theorem fit_mem_splitting {t : N} (h : A ∈ splitting S t) (h' : B ∈ splitting S t) : triangularLift s A B ∈ splitting _ t :=
  mul_mem (map_mem_splitting _ (lift_mem h)) (inv_mem (lift_mem (change_mem h h')))

theorem leg_congr {K' : Finset N} (h : ∀ t, (t ∈ K ↔ t ∈ K') ∨ A ∈ splitting S t ∧ B ∈ splitting S t ∧ a ∈ splitting _ t) :
    leg s K A B a = leg s K' A B a := by
  have u := entry_cases fun t => (h t).imp_right fun h => lift_mem (ι := κ) (change_mem (s := s) h.1 h.2.1)
  have v := entry_cases fun t => (h t).imp_right fun h => mul_mem (inv_mem (lift_mem h.1)) h.2.2
  rw [leg, leg]
  generalize (lift κ (change s A B)).1 = M at u
  generalize ((lift ι A)⁻¹ * a).1 = E at v
  congr 1 <;> ext1 i j
  · obtain h | h | h := u i j <;> simp [sharp, h]
  · obtain rfl | h | h := v i j <;> simp +contextual [s.conj_apply, *]

theorem opp_of_wt [IsReduced S] {H M : Matrix N N (Witt ι)} (h : wt ι Kᶜ * H = M * wt ι Kᶜ) : Opp K (H.map res) (M.map res) := by
  replace h (i j) := congr($h i j)
  simp only [wt, diagonal_mul, mul_diagonal, mul_comm (M _ _)] at h
  refine ⟨fun i a j b => by simpa [a, b] using congr(res $(h i j)), fun i a j b => by simpa [a, b] using congr(res $(h i j)).symm, ?_⟩
  ext i j
  refine if_ctx_congr .rfl (fun e => congrArg res ?_) fun _ => rfl
  by_cases b : j ∈ K <;> simpa [e, b, isRegular_ϖ.left.eq_iff] using h i j

variable (k : Keeps K (change s A B).1) (d : down a = A)
include d

theorem res_error (i j) : res (((lift ι A)⁻¹ * a).1 i j) = (1 : Matrix N N S) i j := congr(($(show down ((lift ι A)⁻¹ * a) = 1 by simp [d])).1 i j)

omit d in
theorem dvd_leg {i j : N} (m : i ∈ K) (n : j ∉ K) : ϖ κ ∣ leg s K A B a i j :=
  Finset.dvd_sum fun l _ => by
    by_cases h : l ∈ K
    exacts [.mul_left (by simp [s.conj_apply, h, n]) _, .mul_right (by simp [sharp, h, m]) _]

include k

theorem fit_mul_wt_mul_leg : (triangularLift s A B).1 * wt κ Kᶜ * leg s K A B a = a.1.map s.φ * wt κ Kᶜ := by
  have u : wt κ Kᶜ * sharp K (lift κ (change s A B)).1 = (lift κ (change s A B)).1 * wt κ Kᶜ := by
    ext1 i j; by_cases a : i ∈ K <;> by_cases b : j ∈ K <;> simp [wt, sharp, a, b, mul_comm, (k i · j)]
  have v := s.wt_mul_Φ (T := Kᶜ) ⟨((lift ι A)⁻¹ * a).1, fun i m j n => (res_error d i j).trans (one_apply_ne (ne_of_mem_of_not_mem m n))⟩
  rw [s.Φ_apply] at v
  rw [leg, mul_assoc, ← mul_assoc (wt κ Kᶜ), u, mul_assoc, v, ← mul_assoc, ← mul_assoc]
  exact congr(($(show triangularLift s A B * lift κ (change s A B) * .map s.φ.toRingHom ((lift ι A)⁻¹ * a) = .map s.φ.toRingHom a by simp [triangularLift])).1 * _)

theorem opp_leg : Opp K ((leg s K A B a).map res) (change s A B).1 := by
  refine ⟨fun i m j n => by simpa using map_dvd res (dvd_leg (by simpa using m) (by simpa using n) : _ ∣ leg s K A B a i j), k, ?_⟩
  ext i j
  refine if_ctx_congr .rfl (fun e => ?_) fun _ => rfl
  have r := res_error d
  rw [map_apply, leg, mul_apply, map_sum]
  generalize ((lift ι A)⁻¹ * a).1 = E at r
  rw [Fintype.sum_eq_single j fun l n => by by_cases b : j ∈ K <;> by_cases c : l ∈ K <;> simp [sharp, s.conj_apply, e, b, c, r, n, (k i · l)]]
  by_cases b : j ∈ K <;> simp [sharp, s.conj_apply, e, b, r]

def unit : GL N (Witt κ) :=
  (isUnit_matrix_iff.2 ((isUnit_iff_isUnit_det _).2 ((opp_leg k d).det ▸ isUnits_det_units (change s A B))) : IsUnit (leg s K A B a)).unit

theorem coe_unit : (unit k d).1 = leg s K A B a := rfl

end RamanujanBound.Tube.Leg
