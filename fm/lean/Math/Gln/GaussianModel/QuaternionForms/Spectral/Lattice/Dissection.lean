import Gln.GaussianModel.QuaternionForms.Spectral.Actions
import Gln.GaussianModel.QuaternionForms.Rings.Action.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function

variable {γ δ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} [MulAction 𝔖 δ] {w : δ}

section
variable {A B : Type} [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] {ρ ρ' ρ'' τ : Act A B} {a : A} {e f : B} {g : 𝔖}

theorem unit_apart (h : ρ ⫫ w) : ρ 1 ⫫ w := h.of fun g e => by rw [← smul_eq_iff.1 e, smul_one]
theorem pad_smul (h : g • ρ = ρ) : ρ.pad (g • a) = g • ρ.pad a := by rw [← smul_pad, h]
@[simp] theorem unit_mul_pad : ρ 1 * ρ.pad a = ρ a := by simp [pad, mul_add, mul_sub]
@[simp] theorem pad_mul_unit : ρ.pad a * ρ 1 = ρ a := by simp [pad, add_mul, sub_mul]

namespace IsSummandQuotient
variable (d : ρ.IsSummandQuotient ρ' ρ'')
include d

theorem quot_one : ρ'' 1 = ρ 1 - ρ' 1 := eq_sub_of_add_eq' d.add
theorem quot_mul_sub : ρ'' 1 * ρ' 1 = 0 := by simp [d.quot_one, sub_mul, d.sub.left]
theorem sub_mul_unit : ρ' 1 * ρ 1 = ρ' 1 := by simp [eq_sub_of_add_eq d.add, sub_mul, d.quot.right]
theorem sub_mul_quot : ρ' 1 * ρ'' 1 = 0 := by simp [d.quot_one, mul_sub, d.sub_mul_unit]
theorem sub_apply (p : a ⫫ ρ) (q : a ⫫ ρ') : ρ' a = ρ a * ρ' 1 := by simp [d.sub.apply q p (unit_apart q.symm).symm]
theorem quot_apply (p : a ⫫ ρ) (q : a ⫫ ρ'') : ρ'' a = ρ'' 1 * ρ a := by simp [← d.quot.apply p q (unit_apart q.symm).symm]
theorem quot_apply' (p : a ⫫ ρ) (q : a ⫫ ρ'') : ρ'' a = (1 - ρ' 1) * ρ a := by rw [d.quot_apply p q, d.quot_one]; simp [sub_mul]

theorem maps_sub (m : τ.Maps ρ f) (h : ρ' 1 ∣ f) : τ.Maps ρ' f := by
  have l : ρ' 1 * f = f := by obtain ⟨c, rfl⟩ := h; simp [← mul_assoc]
  obtain ⟨z, k⟩ := m.exists_frame
  exact .of (z, ρ, ρ') l fun a p => by rw [d.sub_apply (by apart!) (by apart!), mul_assoc, l, k a (by apart!)]

theorem maps_quot (m : ρ.Maps τ f) (h : f * ρ' 1 = 0) : ρ''.Maps τ f := by
  obtain ⟨z, k⟩ := m.exists_frame
  refine .of (z, ρ, ρ'') m.left fun a p => ?_
  rw [d.quot_apply' (by apart!) (by apart!), ← mul_assoc, k a (by apart!)]; simp [mul_sub, h]

end IsSummandQuotient

theorem exists_isSummandQuotient_idem [Nominal A] [Nominal B] (i : e * e = e) (l : ρ 1 * e = e) (r : e * ρ 1 = e) (h : ∀ a, a ⫫ z → e ∣ ρ a * e)
    (p : ρ ⫫ w) (q : e ⫫ w) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ' 1 = e ∧ ρ' ⫫ w ∧ ρ'' ⫫ w := by
  have s : ρ.Preserves (img e) := preserves_of_apart z fun a k => RIdeal.mem_stab_img.2 (h a k)
  obtain ⟨ρ', p', c'⟩ := s.exists_sub i p q
  obtain ⟨ρ'', p'', c''⟩ := s.exists_quotient i p q
  have o' : ρ' 1 = e := by rw [c'.one, r, i]
  have o'' : ρ'' 1 = ρ 1 - e := by simp [c''.one, sub_mul, mul_sub, l, r, i]
  refine ⟨ρ', ρ'', ⟨by simp [o', o''], .of (ρ', ρ, e) (by rw [o', l]) fun a k => ?_, .of (ρ'', ρ, e) (by simp) fun a k => ?_⟩, o', p', p''⟩ <;>
    simp only [apart_prod] at k
  · rw [unit_mul_apply, o', c' k.1 k.2.1 k.2.2, s.mul_idem i k.2.1 k.2.2]
  · rw [apply_mul_unit, o'', c'' k.1 k.2.1 (by apart!)]; simp [sub_mul, mul_sub, s.mul_idem i k.2.1 k.2.2]

end

variable {E R : Type} [VField E] [NRing R] {ρ ρ' ρ'' : Act R (𝒪 E)} {a : R} {s : ℝ} {f : E}

@[simp] theorem coe_unit_mul : (ρ 1 : E) * ρ a = ρ a := mod_cast unit_mul_apply
@[simp] theorem coe_mul_unit : (ρ a : E) * ρ 1 = ρ a := mod_cast apply_mul_unit
theorem coe_pad : (ρ.pad a : E) = ρ a + (1 - ρ 1) := rfl

theorem rank_pad : ‖(ρ.pad a : E)‖ = ‖(ρ a : E)‖ + (1 - ‖(ρ 1 : E)‖) := by
  rw [coe_pad, rank_add_of_blocks (e := (ρ 1 : E)) (f := (ρ 1 : E)), rank_one_sub] <;> simp [mul_sub, sub_mul]

theorem rks_pad (p : 0 ≤ s) : rks s (ρ.pad a : E) = rks s (ρ a : E) + (1 - ‖(ρ 1 : E)‖) := by
  rw [coe_pad, rks_add_of_blocks (e := (ρ 1 : E)) (f := (ρ 1 : E)), rks_idem (e := 1 - (ρ 1 : E)) _ p, rank_one_sub] <;> simp [mul_sub, sub_mul]

theorem lenTo_pad (p : 0 ≤ s) : lenTo s (ρ.pad a : E) = lenTo s (ρ a : E) - s * (1 - ‖(ρ 1 : E)‖) := by
  have i : MeasureTheory.IntegrableOn (fun r => 1 - rks r (ρ a : E)) (Ioc 0 s) := (intervalIntegrable_const.sub (monotone_rks _).intervalIntegrable).1
  rw [lenTo, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (g := fun r => 1 - rks r (ρ a : E) - (1 - ‖(ρ 1 : E)‖))
    fun r m => by simp only [rks_pad m.1.le]; ring, MeasureTheory.integral_sub i (by simp)]
  simp [lenTo, p]

theorem exists_isSummandQuotient (l : ρ 1 * f = f) (i : ∀ a, a ⫫ z → f ∣ ρ a * f) {δ : Type*} [MulAction 𝔖 δ] {w : δ} (p : ρ ⫫ w) (q : f ⫫ w) :
    ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ (ρ' 1 : E) ∣ f ∧ f ∣ ρ' 1 ∧ ρ' ⫫ w ∧ ρ'' ⫫ w := by
  obtain ⟨b, e, -, n, -, k⟩ := exists_quasi_int_apart q
  let x : 𝒪 E := .mk (f * b) n * ρ 1
  have c : (x : E) = f * (b * ρ 1) := mul_assoc ..
  have t {y} (h : f ∣ y) : (x : E) * y = y := by obtain ⟨y, rfl⟩ := h; rw [← mul_assoc, c, ← mul_assoc, mul_assoc _ _ f, l, e]
  obtain ⟨ρ', ρ'', d, o, h⟩ := exists_isSummandQuotient_idem (e := x) (z := z) (𝒪.ext (t ⟨_, c⟩)) (𝒪.ext (by rw [𝒪.coe_mul, c, ← mul_assoc, l]))
    (by simp [x, mul_assoc]) (fun a h => ⟨ρ a * x, 𝒪.ext (t (by rw [𝒪.coe_mul, c, ← mul_assoc]; exact (i a h).mul_right _)).symm⟩) p
    (p.of₂ (q.mul k) fun g u v => 𝒪.ext (by
      rw [𝒪.coe_smul, 𝒪.coe_mul, smul_mul', 𝒪.coe_mk, v, ← 𝒪.coe_smul, ← smul_eq_iff.1 u, smul_one]))
  exact ⟨ρ', ρ'', d, o ▸ ⟨f, (t dvd_rfl).symm⟩, o ▸ ⟨_, c⟩, h⟩

namespace IsSummandQuotient
variable (d : ρ.IsSummandQuotient ρ' ρ'')
include d

theorem gen : ρ.gen.IsSummandQuotient ρ'.gen ρ''.gen := d.push _

theorem rank_unit : ‖(ρ 1 : E)‖ = ‖(ρ' 1 : E)‖ + ‖(ρ'' 1 : E)‖ := by
  rw [← d.add]; exact rank_add coe_unit_mul coe_unit_mul (congrArg 𝒪.val d.sub_mul_quot) (congrArg 𝒪.val d.quot_mul_sub)

variable (p : a ⫫ ρ) (p' : a ⫫ ρ') (p'' : a ⫫ ρ'')
include p p' p''

theorem lenTo_le (s : ℝ) : lenTo s (ρ.pad a : E) ≤ lenTo s (ρ'.pad a : E) + lenTo s (ρ''.pad a : E) := by
  obtain n | n := le_total s 0
  · simp [lenTo_of_nonpos n]
  have u : (ρ a : E) * ρ' 1 = ρ' a := mod_cast (d.sub_apply p p').symm
  have w : (1 - ρ' 1 : E) * ρ a = ρ'' a := mod_cast (d.quot_apply' p p'').symm
  have h := poleAt_triangular (a := (ρ a : E)) (e := ρ' 1) (by simp) (by simp) (by rw [mul_assoc, u]; simp [sub_mul]) s
  have k (x : E) := sub_nonneg.2 (QuaternionForms.lenTo_le n x)
  simp only [u, w, poleAt_eq_sub_lenTo (𝒪.v_nonneg _), ← ENNReal.ofReal_add (k _) (k _), ENNReal.ofReal_le_ofReal_iff (k _)] at h
  simp only [lenTo_pad n, d.rank_unit]; linarith

theorem len_eq : len (ρ.pad a : E) = len (ρ'.pad a : E) + len (ρ''.pad a : E) := by
  have u : ρ.pad a * ρ' 1 = ρ' a := by simp [pad, add_mul, sub_mul, d.sub.left, ← d.sub_apply p p']
  have w : (1 - ρ' 1) * ρ.pad a + ρ' 1 = ρ''.pad a := by
    rw [pad, mul_add, ← d.quot_apply' p p'', pad, d.quot_one]; simp only [mul_sub, sub_mul, d.sub_mul_unit, mul_one, one_mul]; abel
  rw [len_triangular (a := (ρ.pad a : E)) (e := ρ' 1) (by simp) (by simp) (by rw [mul_assoc, ← 𝒪.coe_mul, u]; simp [sub_mul]) (by simp), ← w,
    ← 𝒪.coe_mul, u]
  rfl

end IsSummandQuotient
end QuaternionForms.Act
