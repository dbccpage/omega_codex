import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Splitting
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {L F F' : Type} [CField L] [VField F] [VField F']

namespace SubAux

theorem exists_rks_pos {a : F} (n : v a < 0) : ∃ s > 0, 0 < rks (-s) a := by
  contrapose! n
  exact le_v_iff_rks (s := 0).2 fun r l => le_antisymm (by simpa using n (-r) (by simpa)) (rks_nonneg ..)

variable (φ : L →ₒ F) (h : ∀ c ∈ consts L, 0 ≤ v (φ c))
include h

theorem exists_rescaled (ψ : L →ₒ F') (h' : ∀ c ∈ consts L, 0 ≤ v (ψ c)) {s : ℝ} {a : L} (p : 0 < rks s (φ a)) :
    ∃ u : Lˣ, v (ψ a) ≤ v (ψ u) ∧ (-s : ℝ) ≤ v (φ ↑u⁻¹) := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  obtain ⟨e, o, r, -⟩ := exists_orthogonal (Const L) (r := 1 / (n + 1)) (n + 1) (by positivity) (by simp [mul_inv_le_one])
  let j := φ.comp (Const.incl L)
  have gen (a b : L) : ∃ γ, IsGeneric (𝒪.incl F) {φ a, φ b} (constInt φ h γ) :=
    ((CField.serves L).exists_generic (toFinite {a, b}).countable).imp fun _ g =>
      g.transport (constInt φ h) φ.toNHom (c' := 𝒪.incl F) (fun _ => rfl) (image_pair ..).ge
  have block (i) : ∃ γ δ : Const L, rks s (φ (e i * γ * a * δ * e i)) = 1 / (n + 1) := by
    obtain ⟨γ, g⟩ := gen (e i) a
    obtain ⟨δ, k⟩ := gen (e i * γ * a) (e i)
    have g := g.rks_idem_mul ((o.idem i).map j) (h _ (e i).mem) s
    have k := k.rks_mul_idem ((o.idem i).map j) (h _ (e i).mem) s
    simp only [map_mul, coe_constInt, φ.rank_map, Const.rank_coe, r] at g k ⊢
    exact ⟨γ, δ, by rw [k, g, min_eq_left l.le, min_self]⟩
  choose γ δ b using block
  have u : rks s (φ (∑ i, e i * γ i * a * δ i * e i)) = 1 := by
    rw [map_sum, rks_sum_of_blocks (o.map j.toRingHom) (o.map j.toRingHom) fun i _ => ⟨h _ (e i).mem, h _ (e i).mem, ?_⟩]
    · simp only [b]; simp [field]
    have : φ (e i) * φ (e i) = φ (e i) := (o.idem i).map j
    exact ⟨by simp [j, ← mul_assoc, this], by simp [j, mul_assoc, this]⟩
  rw [rks_eq_one_iff, isUnit_map, ← map_inverse] at u
  refine ⟨u.1.unit, ?_, Ring.inverse_of_isUnit u.1 ▸ u.2⟩
  simp only [IsUnit.unit_spec, map_sum, map_mul]
  have c (c : Const L) := h' c c.mem
  exact le_v_sum fun i _ => (v_le_mul_left (v_mul_nonneg (c _) (c _)) _).trans ((v_le_mul_right (c _) _).trans (v_le_mul_right (c _) _))

theorem exists_separating (ψ : L →ₒ F') (h' : ∀ c ∈ consts L, 0 ≤ v (ψ c)) {a : L} {t : ℝ} (p : t ≤ v (ψ a)) (n : v (φ a) < 0) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ u : Lˣ, (n * t : ℝ) ≤ v (ψ u) ∧ r < v (φ ↑u⁻¹) := by
  obtain ⟨s, q, n⟩ := exists_rks_pos n
  obtain ⟨u, l, i⟩ := exists_rescaled φ h ψ h' n
  rw [neg_neg] at i
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_gt_atTop r] with n m
  exact ⟨u ^ n, by simpa using le_v_pow (p.trans l) n, (EReal.coe_lt_coe_iff.2 m).trans_le (by rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow]; exact le_v_pow i n)⟩

omit h in
theorem exists_mul (φ : F →ₒ F') (s : Surjective φ) (h : ∀ c ∈ consts F, 0 ≤ v (φ c)) (l : ∀ a, 0 < v a → 0 ≤ v (φ a)) :
    ∃ t : ℝ, 0 < t ∧ ∀ a, v (φ a) = t * v a := by
  have int (a : 𝒪 F) : 0 ≤ v (φ a) := not_lt.1 fun n => by
    obtain ⟨τ, p, -⟩ := (VField.isValuation (E := F)).small one_pos
    refine (τ.isUnit.map φ).ne_zero (eq_zero_of_forall_le_v fun r => ?_)
    obtain ⟨n, u, i, m⟩ := (exists_separating φ h (.id F) (fun _ => v_const_nonneg) (t := 0) a.v_nonneg n r).exists
    simpa [← map_mul] using m.le.trans (v_le_mul_right (l (u * τ) (p.trans_le (v_le_mul_left (by simpa using i) _))) _)
  let x := toInt (φ.toNHom.comp (𝒪.incl F)) int
  have f := x.depth_ne_top_iff.2 fun a b e => 𝒪.ext (φ.injective (congrArg 𝒪.val e))
  have p := ENNReal.toReal_pos (fun z => ?_) f
  · obtain ⟨ψ, e, m⟩ := x.exists_opHom f
    obtain rfl : ψ = φ := 𝒪.opHom_ext e
    exact ⟨_, p, fun a => (m _ p (ENNReal.ofReal_toReal f).symm a).1⟩
  obtain ⟨τ, p, -⟩ := (VField.isValuation (E := F')).small one_pos
  obtain ⟨a, e⟩ := s τ
  obtain ⟨d, u, i, j, -⟩ := exists_fraction_right a
  have : rks 0 (φ (a * d)) = ‖a * d‖ := x.rks_depth_zero z le_rfl (.mk _ j)
  rw [← φ.rank_map, map_mul, e, rks_eq_zero (p.trans_le (v_le_mul_right (b := φ d) (int (.mk d i)) _))] at this
  exact (τ.isUnit.mul (u.map φ)).ne_zero (norm_eq_zero.1 this.symm)

end SubAux

theorem ValuedSub.exists_within (φ : L →ₒ F) (h : ∀ c ∈ consts L, 0 ≤ v (φ c)) {a : L} (n : rks 0 (φ a) < ‖a‖ ∨ v (φ a) < 0) :
    ∃ b s s', 0 < s ∧ Within s s' (φ b) := by
  obtain ⟨b, s, p, l, z⟩ : ∃ (b : L) (s : ℝ), 0 < s ∧ s ≤ v (φ b) ∧ 0 < ‖φ b‖ := by
    obtain n | n := n
    · obtain ⟨s, l, p⟩ := ((((tendsto_rks_right ..).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually_lt_const n).and
        self_mem_nhdsWithin).exists
      obtain ⟨b, k, -⟩ := exists_splits φ h s a
      exact ⟨a - a * b * a, s, p, by simpa using k.rest, by simpa [k.rank_rest]⟩
    · obtain ⟨s, p, l⟩ := SubAux.exists_rks_pos n
      obtain ⟨b, k, -⟩ := exists_splits φ h (-s) a
      exact ⟨b, s, p, by simpa using k.inv, k.rank ▸ l⟩
  obtain ⟨s', z⟩ := ((tendsto_rks_atTop _).eventually_const_lt z).exists
  obtain ⟨u, i, j⟩ := SubAux.exists_rescaled φ h φ h z
  exact ⟨u, s, s', p, u.isUnit.map φ, l.trans i, by rwa [← SubAux.map_inverse, Ring.inverse_unit]⟩

def IsValuation.Field {w : L → EReal} (_ : IsValuation w) : Type := L

namespace IsValuation

variable {w w' : L → EReal} (h : IsValuation w)

instance : VField h.Field := h.vField
def toField : L →ₒ h.Field := .id L
def ofField : h.Field →ₒ L := .id L
@[simp] theorem ofField_toField (a) : h.ofField (h.toField a) = a := rfl
@[simp] theorem toField_ofField (a) : h.toField (h.ofField a) = a := rfl
@[simp] theorem v_toField (a) : v (h.toField a) = w a := rfl
@[simp] theorem toField_mem_consts {a} : h.toField a ∈ consts h.Field ↔ a ∈ consts L := .rfl

include h

theorem exists_mul (h' : IsValuation w') (l : ∀ a, 0 < w a → 0 ≤ w' a) : ∃ t : ℝ, 0 < t ∧ ∀ a, w' a = t * w a :=
  SubAux.exists_mul (h'.toField.comp h.ofField) surjective_id (fun _ => v_const_nonneg (E := h'.Field)) l

theorem exists_separating (h' : IsValuation w') {a : L} (p : 0 < w a) (n : w' a < 0) : ∃ c : Lˣ, 1 < w c ∧ 1 < w' ↑c⁻¹ := by
  obtain ⟨t, p, l⟩ := EReal.exists_between_coe_real p
  obtain ⟨n, ⟨u, i, j⟩, m⟩ := ((SubAux.exists_separating h'.toField (fun _ => v_const_nonneg (E := h'.Field)) h.toField
    (fun _ => v_const_nonneg (E := h.Field)) l.le n 1).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (EReal.coe_pos.1 p)).eventually_gt_atTop 1)).exists
  exact ⟨u, (EReal.coe_lt_coe_iff.2 m).trans_le i, j⟩

end IsValuation
end QuaternionForms
