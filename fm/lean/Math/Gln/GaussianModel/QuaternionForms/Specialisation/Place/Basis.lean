import Gln.GaussianModel.QuaternionForms.Specialisation.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results
import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms.Special.Place
open GaussianFoundations.Laurent Set Function

variable {L E k A : Type} [CField L] [OpField E] [OpField k] [NRing A] {R : CSubring L}

scoped macro "member" : tactic => `(tactic| focus ((repeat' with_reducible first
  | assumption | exact one_mem _ | exact zero_mem _ | exact CSubring.coe_const_mem _ _ | exact CSubring.Ty.mem _ | exact coe_entire_mem _ _
  | apply mul_mem | apply add_mem | apply sub_mem | apply neg_mem | apply CSubring.smul_mem) <;> fail "member failed"))

theorem assoc {M : Type*} [Semigroup M] {a b c : M} (h : a * b = c) (x : M) : x * a * b = x * c := by rw [mul_assoc, h]
theorem assoc' {M : Type*} [Semigroup M] {a b c d : M} (h : a * b * c = d) (x : M) : x * a * b * c = x * d := by simp only [← h, mul_assoc]

theorem inverse_eq {a b : E} (h : a * b = 1) : Ring.inverse a = b := by
  rw [← mul_one (Ring.inverse a), ← h, Ring.inverse_mul_cancel_left _ _ (.of_mul_eq_one _ h)]

theorem rank_le_of_dvd {a b : E} : a ∣ b → ‖b‖ ≤ ‖a‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..
theorem rank_image {a p : E} (h : p * a = a) (d : a ∣ p) : ‖p‖ = ‖a‖ := (rank_le_of_dvd d).antisymm (rank_le_of_dvd ⟨a, h.symm⟩)
theorem idem_image {a p : E} (h : p * a = a) (d : a ∣ p) : p * p = p := by obtain ⟨y, e⟩ := d; nth_rw 2 3 [e]; rw [← mul_assoc, h]

theorem exists_const_idem (k : Type) [OpField k] (a : E) : ∃ e : k, e * e = e ∧ ‖e‖ = ‖a‖ := exists_idempotent k (norm_nonneg _) (rank_le_one _)

theorem exists_block {c : k →ᵣ A} (s : c.Serves) (x : A →ᵣ E) (a : A) :
    ∃ e γ δ : k, e * e = e ∧ IsUnit γ ∧ ‖e‖ = ‖x a‖ ∧ ‖x (c e * c γ * a * c δ * c e)‖ = ‖x a‖ := by
  have G (a b : A) : ∃ γ, IsUnit γ ∧ ‖x (a * c γ * b)‖ = min ‖x a‖ ‖x b‖ := by
    obtain ⟨γ, h⟩ := s.exists_generic (toFinite {a, b}).countable
    exact ⟨γ, h.isUnit, by simpa using (image_pair x a b ▸ h.map x).rank_mul⟩
  obtain ⟨e, i, r⟩ := exists_const_idem k (x a)
  have : ‖x (c e)‖ = ‖x a‖ := ((x.comp c).rank_map e).trans r
  obtain ⟨γ, u, h⟩ := G (c e) a
  obtain ⟨δ, -, k⟩ := G (c e * c γ * a) (c e)
  exact ⟨e, γ, δ, i, u, r, by rw [k, h, this, min_self, min_self]⟩

theorem exists_complement (a : L) : ∃ (e : Const L) (p : L), e * e = e ∧ ‖e‖ = ‖a‖ ∧ a ∣ p ∧ e * p = e ∧ p * e = p := by
  obtain ⟨e, _, δ, i, ⟨γ, rfl⟩, r, h⟩ := exists_block (CField.serves L) (.id L) a
  obtain ⟨y, q⟩ := mul_dvd_of_rank (a := (e : L)) (b := (γ : Const L) * a * δ * e) (by simpa [← mul_assoc, r] using h.ge)
  have j : (γ⁻¹ * e * γ : Const L) * (γ⁻¹ * e * γ) = γ⁻¹ * e * γ := by simp [← mul_assoc, assoc i]
  obtain ⟨w, k⟩ : ((γ⁻¹ * e * γ : Const L) : L) * a ∣ (γ⁻¹ * e * γ : Const L) := ⟨δ * e * y * (γ : Const L), by
    push_cast; nth_rw 1 [q]; simp only [mul_assoc]⟩
  refine ⟨_, a * w * (γ⁻¹ * e * γ : Const L), j, ?_, ⟨_, mul_assoc ..⟩, ?_, by rw [mul_assoc, ← Const.coe_mul, j]⟩
  · rw [rank_mul_unit γ.isUnit, rank_unit_mul γ⁻¹.isUnit, r]; rfl
  · rw [← mul_assoc, ← mul_assoc, ← k, ← Const.coe_mul, j]

variable (h : R.Resolves)
include h

theorem exists_resolvent (a : L) : ∃ γ ρ : R.Ty, a * ρ = (1 + γ * ρ : R.Ty) ∧ ρ * a = (1 + ρ * γ : R.Ty) :=
  let ⟨γ, m, ρ, n, e⟩ := h a
  ⟨.mk γ (R.const_mem m), .mk ρ n, by simp [← e, sub_mul], by simp [← mul_eq_one_symm e, mul_sub]⟩

theorem exists_image (a : L) : ∃ p : R.Ty, p * a = a ∧ a ∣ p ∧ ∀ (E : Type) [OpField E] (x : R.Ty →ᵣ E), ‖a‖ ≤ ‖x p‖ := by
  obtain ⟨e, p, i, r, d, ep, pe⟩ := exists_complement a
  obtain ⟨f, hf⟩ : ∃ f, f = R.ofConst e := ⟨_, rfl⟩
  rw [show (e : L) = f by simp [hf]] at ep pe
  obtain ⟨γ, ρ, u, w⟩ := exists_resolvent h (p - f)
  obtain ⟨X, hX⟩ : ∃ X : R.Ty, X = p * ρ := ⟨1 + γ * ρ + f * ρ, by rw [CSubring.Ty.coe_add, ← u]; simp [sub_mul]⟩
  push_cast at u w
  have ff : (f : L) * f = f := hf ▸ congrArg Const.val i
  have k : ρ * (1 - f - γ * f) * p = f := by
    linear_combination (norm := noncomm_ring) w * f - ρ * pe + ρ * ff - ρ * (1 + γ) * ep
  have key : (X * (1 - f - γ * f) : R.Ty) * p = p := by push_cast; rw [hX, assoc' k, pe]
  refine ⟨X * (1 - f - γ * f), ?_, d.trans (by simp [hX, mul_assoc]), fun E _ x => ?_⟩
  · obtain ⟨y, q⟩ := d
    obtain ⟨t, rfl⟩ : p ∣ a := q ▸ mul_dvd_of_rank (by simpa [← q, ep, ← r] using (rank_mul_le_right (f : L) p).trans_eq' (by rw [ep]; simp [hf, r] : ‖f * p‖ = ‖a‖))
    rw [← mul_assoc, key]
  · have : 1 = (1 - f - γ * f) * (X * (1 - f - γ * f)) * X - γ * R.ofConst (1 - e) * ρ := by
      rw [map_sub, map_one, ← hf]; ext; push_cast at key ⊢; rw [hX] at key ⊢
      linear_combination (norm := noncomm_ring) (1 + γ) * ep * ρ - u - (1 - f - γ * f) * key * ρ
    have := (congrArg (‖x ·‖) this).le
    simp only [map_one, norm_one] at this
    rw [map_sub, map_mul, map_mul, map_mul x _ ρ, map_mul x γ] at this
    grw [norm_sub_le, rank_mul_le_mid, rank_mul_le_mid] at this
    rw [← R.ofConst.comp_apply x, NHom.rank_map, rank_one_sub i] at this; linarith

theorem exists_coimage (a : L) : ∃ q ∈ R, a * q = a ∧ ∃ y, q = y * a := by
  obtain ⟨y, r⟩ := OpField.regular a
  obtain ⟨p, e, ⟨t, d⟩, -⟩ := exists_image h (1 - y * a)
  exact ⟨1 - p, by member, by linear_combination (norm := noncomm_ring) r * t - a * d, (1 - p) * y, by linear_combination (norm := noncomm_ring) -e⟩

theorem rank_map_idem (x : R.Ty →ᵣ E) {p : R.Ty} (i : p * p = p) : ‖x p‖ = ‖(p : L)‖ := by
  have le {p : R.Ty} (i : p * p = p) : ‖(p : L)‖ ≤ ‖x p‖ := by
    obtain ⟨q, -, ⟨y, d⟩, l⟩ := exists_image h (p : L)
    refine (l E x).trans (rank_le_of_dvd (map_dvd x ⟨q, ?_⟩))
    ext; rw [CSubring.Ty.coe_mul, d, ← mul_assoc, ← CSubring.Ty.coe_mul, i]
  have := le (IsIdempotentElem.one_sub i)
  rw [map_sub, map_one, rank_one_sub (IsIdempotentElem.map i x)] at this
  push_cast at this; rw [rank_one_sub (mod_cast i)] at this
  linarith [le i]

theorem rank_map_le (x : R.Ty →ᵣ E) (a : R.Ty) : ‖x a‖ ≤ ‖(a : L)‖ := by
  obtain ⟨p, e, d, -⟩ := exists_image h (a : L)
  rw [← rank_image e d, ← rank_map_idem h x (mod_cast idem_image e d)]
  exact rank_le_of_dvd (map_dvd x ⟨a, mod_cast e.symm⟩)

theorem isUnit_of_map (x : R.Ty →ᵣ E) {a : R.Ty} (u : IsUnit (x a)) : IsUnit (a : L) :=
  isUnit_iff_rank.2 ((rank_le_one (a : L)).antisymm (isUnit_iff_rank.1 u ▸ rank_map_le h x a))

end QuaternionForms.Special.Place
