import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.CartierEigenspaces

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Matrix Formal MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false

section
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] {c : ℕ → K} {i : ι}

theorem coeff_typical (j) : coeff (.single i (p ^ j)) (typical p c i) = c j :=
  ((Finsupp.single_injective i).comp (Nat.pow_right_injective (Fact.out : p.Prime).two_le)).extend_apply c 0 j

theorem coeff_typical_eq_zero {d} (h : ¬∃ j, Finsupp.single i (p ^ j) = d) : coeff d (typical p c i) = 0 := extend_apply' _ _ _ h

theorem eq_typical {f : MvPowerSeries ι K} (a : ∀ j, coeff (.single i (p ^ j)) f = c j) (b : ∀ d, (¬∃ j, Finsupp.single i (p ^ j) = d) → coeff d f = 0) :
    f = typical p c i := by
  ext d
  obtain ⟨j, rfl⟩ | z := em (∃ j, Finsupp.single i (p ^ j) = d)
  exacts [by rw [a, coeff_typical], by rw [b d z, coeff_typical_eq_zero z]]

theorem Germ.coeff_axis {R : Type*} [CommRing R] (f : PowerSeries R) (i : ι) (d) :
    coeff d ((Germ.proj fun _ => i).pull f) = if d = .single i (d i) then PowerSeries.coeff (d i) f else 0 := by
  rw [← PowerSeries.coeff_subst_single, Germ.pull_eq]; rfl

end

namespace Torus.Power
variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {σ : M →+* Qbar} {β β' : ℕ → Qbar} {i : ι} {c : (M →+* Qbar) → ℕ → Qbar}

theorem coeff_series (k j) : coeff (.single i (P.p ^ j)) (α.series φ P.p c σ k) = if α.col i = k ∧ turn φ j (α.type i) = σ then c (α.type i) j else 0 := by
  rw [series, map_sum, Fintype.sum_eq_single i, coeff_typical]
  exact fun l n => coeff_typical_eq_zero (by simp [Finsupp.single_eq_single_iff, n, P.prime.ne_zero])

theorem coeff_series_eq_zero {d} (h : ¬∃ i j, Finsupp.single i (P.p ^ j) = d) (k) : coeff d (α.series φ P.p c σ k) = 0 :=
  (map_sum ..).trans (Finset.sum_eq_zero fun i _ => coeff_typical_eq_zero fun e => h ⟨i, e⟩)

variable (α φ P) in
structure Top (σ : M →+* Qbar) (β : ℕ → Qbar) : Prop where
  mem : β ∈ α.good φ P σ 0
  le : ∀ β' ∈ α.good φ P σ 0, P.v (β' 0) ≤ P.v (β 0)

theorem Top.of_le (t : α.Top φ P σ β) (g : β' ∈ α.good φ P σ 0) (h : P.v (β 0) ≤ P.v (β' 0)) : α.Top φ P σ β' := ⟨g, fun _ m => (t.le _ m).trans h⟩
theorem Top.v_eq (t : α.Top φ P σ β) (t' : α.Top φ P σ β') : P.v (β' 0) = P.v (β 0) := (t.le _ t'.mem).antisymm (t'.le _ t.mem)

variable [A.Algebraic] (H : α.Host P)

theorem Host.top (g : β ∈ α.good φ P (α.type i) 0) (h : ∀ k, P.v (H.lie i k) ≤ P.v (β 0)) : α.Top φ P (α.type i) β := ⟨g, fun β' m => by
  obtain ⟨x, -, e⟩ := (H.mem_good (α.col i)).1 m
  rw [← (congrFun (H.lie_curve e) i).trans (Pi.single_eq_same ..)]
  exact P.v.map_sum_le fun k _ => (map_mul ..).trans_le ((mul_le_of_le_one_right' (P.v_le _)).trans (h k))⟩

variable (s : P.Separates M) (f : P.Frobenius 1 φ)
include H s f

theorem Host.lie_le (t : α.Top φ P (α.type i) β) (k) : P.v (H.lie i k) ≤ P.v (β 0) := by
  obtain ⟨β', g, -, e⟩ := H.exists_good s f (Pi.single k 1) i
  simpa [e, mulVec, dotProduct, Pi.single_apply, apply_ite Subtype.val] using t.le _ g

theorem Host.exists_top (i) : ∃ β ∈ numbers ℕ, α.Top φ P (α.type i) β := by
  have := α.nonempty
  obtain ⟨k, h⟩ := Finite.exists_max fun k => P.v (H.lie i k)
  obtain ⟨β, g, n, e⟩ := H.exists_good s f (Pi.single k 1) i
  exact ⟨β, n, H.top g (by simpa [e, mulVec, dotProduct, Pi.single_apply, apply_ite Subtype.val] using h)⟩

theorem Host.top_ne_zero (t : α.Top φ P (α.type i) β) : β 0 ≠ 0 := fun z =>
  (H.isUnit_lie.map detMonoidHom).ne_zero (det_eq_zero_of_row_eq_zero i fun k => by simpa [z] using H.lie_le s f t k)

theorem Host.exists_ratio (t : α.Top φ P (α.type i) β) (g : β' ∈ α.good φ P (α.type i) 0) :
    ∃ c : P.ring, β' 0 = c * β 0 ∧ (β' ∈ α.good φ P (α.type i) 2 ↔ P.v c < 1) := by
  obtain ⟨x, -, e⟩ := (H.mem_good (α.col i)).1 t.mem
  obtain ⟨y, -, e'⟩ := (H.mem_good (α.col i)).1 g
  have z := H.top_ne_zero s f t
  obtain ⟨k, u⟩ : ∃ k, IsUnit (jacobian x.germ k ()) := by
    by_contra! h
    refine (P.v.map_sum_lt (P.v.ne_zero_iff.2 z) fun k _ => ?_).ne (congrArg P.v ((congrFun (H.lie_curve e) i).trans (Pi.single_eq_same ..)))
    rw [map_mul]
    exact (mul_le_mul' (H.lie_le s f t k) le_rfl).trans_lt (mul_lt_of_lt_one_right (P.v.pos_iff.2 z) (P.not_isUnit_iff.1 (h k)))
  have r : (fun k => (jacobian y.germ k ()).1) = (β' 0 / β 0) • fun k => (jacobian x.germ k ()).1 :=
    mulVec_injective_of_isUnit H.isUnit_lie (by rw [mulVec_smul, H.lie_curve e, H.lie_curve e', ← Pi.single_smul]; simp [z])
  obtain ⟨c, l⟩ : ∃ c : P.ring, c.1 = β' 0 / β 0 :=
    let ⟨w, o⟩ := u.exists_right_inv; ⟨jacobian y.germ k () * w, by rw [Subring.coe_mul, congrFun r k]; simp [mul_assoc, ← Subring.coe_mul, o]⟩
  replace r k : jacobian y.germ k () = c * jacobian x.germ k () := Subtype.ext (by simpa [l] using congrFun r k)
  refine ⟨c, by simp [l, z], ?_⟩
  rw [H.mem_good (α.col i), ← e', Model.curves, AddSubgroup.mem_map_iff_mem Model.coeffs_injective, ← P.res_eq_zero]
  refine (forall_congr' fun k => mem_deep_two.trans ((and_iff_right (Germ.constantCoeff_apply ..)).trans Unique.forall_iff)).trans
    (?_ : (∀ k, P.res (jacobian y.germ k ()) = 0) ↔ _)
  simp only [r, map_mul]
  exact ⟨fun h => (u.map P.res).mul_left_eq_zero.1 (h k), fun h k => by rw [h, zero_mul]⟩

theorem Host.top_iff (g : β ∈ α.good φ P (α.type i) 0) : α.Top φ P (α.type i) β ↔ β ∉ α.good φ P (α.type i) 2 := by
  obtain ⟨β', -, t⟩ := H.exists_top s f i
  obtain ⟨c, e, h⟩ := H.exists_ratio s f t g
  rw [h, not_lt, ← le_mul_iff_one_le_left (P.v.pos_iff.2 (H.top_ne_zero s f t)), ← map_mul, ← e]
  exact ⟨fun k => k.le _ t.mem, t.of_le g⟩

theorem Host.exists_normal (t : ∀ i, α.Top φ P (α.type i) (c (α.type i))) (n : ∀ i, c (α.type i) ∈ numbers ℕ) :
    ∃ X : Model A H.Λ P, α.Normal φ X H.b fun σ j => c σ j / P.p ^ α.steps φ σ j := by
  choose x _ e using fun i => AddSubgroup.mem_map.1 ((H.mem_good (α.col i)).1 (t i).mem)
  obtain ⟨η, l⟩ : ∃ η : Germ ι ι P.ring, ∀ i, H.X.log.comp (η.map P.ring.subtype) i =
      ∑ k, α.coord (H.b k) i • α.series φ P.p (fun σ j => c σ j / P.p ^ α.steps φ σ j) (α.type i) k := by
    refine ⟨(∑ i, H.X.law.change (.proj fun _ => i) (x i)).germ, fun i => (map_sum (H.X.isLog i).pt ..).trans ?_⟩
    simp only [series, Finset.smul_sum, Law.IsLog.pt_change, Germ.map_proj]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans Finset.sum_comm
    ext d
    rw [Germ.coeff_axis, show PowerSeries.coeff (d k) ((H.X.isLog i).pt (x k)) = _ from congr($(e k) i (d k))]
    obtain ⟨j, rfl⟩ | z := em (∃ j, Finsupp.single k (P.p ^ j) = d)
    · simp [curve_pow, coeff_typical, ite_and, mul_div_assoc]
    · simpa [coeff_typical_eq_zero z] using fun h : d = .single k (d k) => curve_eq_zero (fun ⟨j, e⟩ => z ⟨j, by rw [e, ← h]⟩) _ i
  have j : H.lie * (jacobian η).map P.ring.subtype = diagonal fun i => c (α.type i) 0 := by
    have := (α.isUnit_base H.frame.exists_eq).invertible
    rw [lie, mul_assoc, ← Germ.jacobian_map, ← Germ.jacobian_comp, inv_mul_eq_iff_eq_mul_of_invertible]
    ext i k
    rw [Germ.jacobian_apply, l, ← pow_zero P.p]
    simp only [map_sum, coeff_smul, coeff_series]; simp [base, ite_and]
  have z i := H.top_ne_zero s f (t i)
  have u : IsUnit (jacobian η) := by
    let T : Matrix ι ι P.v.integer := .of fun i k => ⟨H.lie i k / c (α.type i) 0, (map_div₀ ..).trans_le (div_le_one_of_le₀ (H.lie_le s f (t i) k) zero_le)⟩
    have : P.v.integer.subtype.mapMatrix T * P.ring.subtype.mapMatrix (jacobian η) = 1 := by
      rw [show P.v.integer.subtype.mapMatrix T = diagonal (fun i => (c (α.type i) 0)⁻¹) * H.lie by ext; simp [T, inv_mul_eq_div], mul_assoc,
        RingHom.mapMatrix_apply, j]; simp [z]
    replace := congr(P.v ($this).det)
    rw [det_mul, ← RingHom.map_det, ← RingHom.map_det, det_one, map_one, map_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (P.isUnit_iff.2 (eq_one_of_one_le_mul_right T.det.2 (P.v_le _) this.ge))
  have d : (H.X.log.comp (η.map P.ring.subtype)).Defined := fun i => by
    simp only [l, map_sum, coeff_smul, series]
    refine numbers_sum fun k => numbers_mul (numbers_const _) (numbers_sum fun k => ?_)
    refine (numbers_div (n k) (numbers_pow P.p (α.steps φ (α.type k)))).imp fun s h d => ?_
    obtain ⟨j, rfl⟩ | z := em (∃ j, Finsupp.single k (P.p ^ j) = d)
    exacts [by simp [coeff_typical, ite_mem, h j], by simp [coeff_typical_eq_zero z]]
  replace d := (Germ.Defined.inv H.X.log_field H.X.isUnit_jacobian).comp d
  rw [← Germ.comp_assoc, Germ.inv_comp H.X.isUnit_jacobian, Germ.id_comp] at d
  obtain ⟨Y, h, -⟩ := H.X.exists_change η u d
  exact ⟨Y, fun i => h ▸ l i⟩

end Torus.Power
end SteinbergForms.Abelian
