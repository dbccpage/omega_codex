import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Splitting
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results
import Gln.GaussianModel.QuaternionForms.Rings.Action.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Special.Place

variable {L E F : Type} [CField L] [OpField E] [VField F] {s s' : ℝ}

namespace Special.Scale

variable {z : Special L E} {τ : L}

@[irreducible] def ofValued (φ : F →ₒ L) (h : ∀ a, 0 < v a → z.Vanishes (φ a)) : z.Scale where
  Has s s' τ := ∃ a, Within s s' a ∧ φ a = τ
  isUnit := fun ⟨_, w, e⟩ => e ▸ w.unit.map φ
  smul g := fun ⟨_, w, e⟩ => ⟨_, w.smul g, by simp [e]⟩
  mul := fun ⟨_, w, e⟩ ⟨_, u, f⟩ _ => ⟨_, w.mul u, by simp [e, f]⟩
  inverse := fun ⟨a, w, e⟩ => ⟨_, w.inverse, .symm (inverse_eq (by rw [← e, ← map_mul, Ring.mul_inverse_cancel a w.unit, map_one]))⟩
  exists_has l := let ⟨a, w⟩ := exists_within F l; ⟨_, _, _, le_rfl, le_rfl, a, w, rfl⟩
  vanishes := fun ⟨a, w, e⟩ p => e ▸ h a ((EReal.coe_pos.2 p).trans_le w.le)

variable {φ : F →ₒ L} {h : ∀ a, 0 < v a → z.Vanishes (φ a)}

theorem has_ofValued : (ofValued φ h).Has s s' τ ↔ ∃ a, Within s s' a ∧ φ a = τ := by unfold ofValued; rfl

@[simp] theorem val_ofValued (a : F) : (ofValued φ h).val (φ a) = v a := by
  have le (a) : v a ≤ (ofValued φ h).val (φ a) := le_of_reals fun s l => by
    obtain ⟨r, m, l⟩ := EReal.exists_between_coe_real l
    obtain ⟨t, n, l⟩ := EReal.exists_between_coe_real l
    norm_cast at m n
    obtain ⟨τ, w⟩ := exists_within F (neg_lt_neg m)
    simpa using (ofValued φ h).le_val_of_finite (a := φ a) (has_ofValued.2 ⟨τ, w, rfl⟩)
      (map_mul φ a τ ▸ (h _ ((EReal.coe_pos.2 (by linarith)).trans_le (le_v_mul l.le w.le))).1)
  refine (le a).antisymm' (le_of_reals fun s l => le_v_of_rks ?_)
  obtain ⟨r, m, l⟩ := EReal.exists_between_coe_real l
  obtain ⟨b, k⟩ := exists_splits s a
  have := vanishes_of_pos _ ((EReal.coe_pos.2 (by norm_cast at m; linarith)).trans_le (le_val_mul _ l.le (k.inv.trans (le b)) le_rfl))
  rw [← k.rank_left, ← φ.rank_map, map_mul, this.eq_zero_of_idem (by simp only [← map_mul, k.idem_left]), norm_zero]

@[simp] theorem mem_tight_ofValued (a : F) : φ a ∈ (ofValued φ h).tight :=
  (coe_tight _).ge (map_mem_closure φ.continuous (VField.isValuation.dense a) fun _ _ => by simpa)

end Special.Scale

theorem Special.isValuation (z : Special L E) {w : L → EReal} (mul : ∀ a b, w a + w b ≤ w (a * b)) (dense : Dense {a | ⊥ < w a})
    (fin : ∀ a ∈ z.finite, 0 ≤ w a) (pos : ∀ a, 0 < w a → z.Vanishes a) (φ : F →ₒ L) (le : ∀ a, v a ≤ w (φ a)) :
    IsValuation w ∧ ∀ a, w (φ a) = v a := by
  have e := (Scale.ofValued φ fun a p => pos _ (p.trans_le (le a))).val_eq mul fin (fun a p => (pos a p).1)
    fun _ _ _ h => let ⟨a, k, e⟩ := Scale.has_ofValued.1 h; e ▸ k.le.trans (le a)
  rw [← e] at dense ⊢
  exact ⟨Scale.isValuation _ fun a => (Scale.coe_tight _).ge (dense a), Scale.val_ofValued⟩

namespace Special.Centred

variable {z : Special F E} (h : z.Centred) {a c : F}
include h

theorem v_nonneg (f : a ∈ z.finite) : 0 ≤ v a := (Scale.val_nonneg _ f).trans_eq (Scale.val_ofValued (φ := .id F) (h := h) a)

theorem vanishes (n : rks 0 a = 0) : z.Vanishes a := z.isClosed_vanishes.closure_subset <| Metric.mem_closure_iff.2 fun _ p =>
  (exists_of_rks_lt (n.trans_lt p)).imp fun b k => ⟨h k.1, dist_eq_norm a b ▸ k.2⟩

theorem rank_le (a : F) : ‖z a‖ ≤ rks 0 a := by
  by_cases f : a ∈ z.finite
  · refine le_of_forall_gt fun _ l => ?_
    obtain ⟨b, p, l⟩ := exists_of_rks_lt l
    simpa [z.map_sub f (h p).1, (h p).2] using (z.rank_le _).trans_lt l
  · simp [z.junk f]

theorem pol_le (a : F) : z.pol a ≤ rks 0 a := le_of_forall_gt fun _ l => let ⟨_, p, l⟩ := exists_of_rks_lt l; (z.pol_le (h p).1 a).trans_lt l
theorem rks_le (n : s < 0) (a : F) : rks s a ≤ z.pol a := le_pol z fun _ f => QuaternionForms.rks_le ((EReal.coe_neg'.2 n).trans_le (h.v_nonneg f)) a

theorem of_const (m : c ∈ consts F) (n : rks 0 (a - c) = 0) : a ∈ z.finite ∧ z a = z c := by
  obtain ⟨f, e⟩ := h.vanishes n
  exact ⟨by simpa using add_mem f (z.finite.const_mem m), by simpa [e] using z.map_add f (z.finite.const_mem m)⟩

end Special.Centred

namespace Special.Place

variable (F) in
def integral : CSubring F := ⟨integers F, fun _ => v_const_nonneg, by simp⟩

theorem resolves_integral : (integral F).Resolves := fun a => by
  obtain ⟨γ, h⟩ := (eventually_isRow a (-1)).exists
  obtain ⟨c, p, e⟩ := h.right
  exact ⟨γ, γ.mem, -c, neg_mem p, by linear_combination (norm := noncomm_ring) e⟩

end Special.Place

namespace NHom

variable (x : 𝒪 F →ᵣ E) {a : F}

def special (x : 𝒪 F →ᵣ E) : Special F E := .extend resolves_integral x

theorem mem_special (h : 0 ≤ v a) : a ∈ x.special.finite := Special.le_extend resolves_integral x h
@[simp] theorem special_coe (a : 𝒪 F) : x.special a = x a := Special.extend_coe resolves_integral x a

variable {x} (h : ∀ a : 𝒪 F, 0 < v (a : F) → x a = 0)
include h

theorem centred_special : x.special.Centred := fun a p => ⟨x.mem_special p.le, (x.special_coe (.mk a p.le)).trans (h _ p)⟩
theorem mem_special_iff : a ∈ x.special.finite ↔ 0 ≤ v a := ⟨(centred_special h).v_nonneg, x.mem_special⟩

theorem rank_special (i : 0 ≤ v a) : ‖x.special a‖ = rks 0 a := ((centred_special h).rank_le a).antisymm <| by
  obtain ⟨b, k⟩ := exists_splits 0 a
  rw [← k.rank, ← rank_quasi _ (x.mem_special i) (x.mem_special (by simpa using k.inv)) k.quasi]; exact rank_mul_le_left ..

theorem tendsto_pol_special (a : F) : Tendsto (rks · a) (𝓝[<] 0) (𝓝 (x.special.pol a)) := by
  obtain ⟨γ, m, ρ, n, e⟩ := resolves_integral a
  have t := ((tendsto_rks_right (-0) ρ).comp (tendsto_neg_nhdsLT.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self))).const_sub 1
  rw [neg_zero, ← rank_special h n, ← pol_resolvent _ (CSubring.const_mem _ m) (x.mem_special n) e] at t
  refine t.squeeze' tendsto_const_nhds (eventually_nhdsWithin_of_forall fun s l => ?_) (eventually_nhdsWithin_of_forall fun s l => (centred_special h).rks_le l a)
  have := le_rks_add_rks_inverse e (add_neg_cancel s).ge
  dsimp; linarith [rks_sub_le s a γ, rks_eq_zero_of_le (v_const_nonneg m) l]

end NHom

theorem Special.Place.mem_red {a : F} : a ∈ red.special.finite ↔ 0 ≤ v a := NHom.mem_special_iff fun _ => red_eq_zero_of_pos

theorem v_nonneg_of_entire (φ : L →ₒ F) (h : ∀ c ∈ consts L, 0 ≤ v (φ c)) {a : L} (m : a ∈ entire L) : 0 ≤ v (φ a) :=
  mem_red.1 ((Special.mem_comp _).1 (m _ (red.special.comp φ fun c m => mem_red.2 (h c m))))

@[simp] theorem Entire.v_nonneg (a : Entire F) : 0 ≤ v (a : F) := mem_red.1 (Special.coe_entire_mem _ a)

variable (F) in
def Entire.toInt : Entire F →ᵣ 𝒪 F := ⟨⟨⟨⟨fun a => .mk (a : F) a.v_nonneg, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem Entire.coe_toInt (a : Entire F) : (toInt F a : F) = a := rfl

theorem 𝒪.exists_entire (a : 𝒪 F) : ∃ p q : Entire F, IsUnit (Entire.toInt F q) ∧ a * Entire.toInt F q = Entire.toInt F p :=
  let ⟨γ, ρ, e, _⟩ := exists_resolvent (resolves_entire F) (a : F)
  ⟨1 + γ * ρ, ρ, .of_mul_eq_one_right (a - Entire.toInt F γ) (𝒪.ext (by simp [sub_mul, e])), 𝒪.ext e⟩

theorem Entire.act_ext {B : Type} [Ring B] [MulSemiringAction 𝔖 B] {ρ ρ' : Act (𝒪 F) B} (h : ∀ a, ρ (toInt F a) = ρ' (toInt F a)) : ρ = ρ' := by
  ext a
  obtain ⟨p, q, ⟨u, k⟩, e⟩ := a.exists_entire
  have := congrArg (· * ρ ↑u⁻¹) (h p)
  simp only [← e, map_mul, ← h q] at this
  simp only [← k, mul_assoc, ← map_mul, u.mul_inv, mul_one] at this
  rw [this, show ρ 1 = ρ' 1 from h 1, Act.apply_mul_one]

theorem Entire.exists_act {B : Type} [Ring B] [MulSemiringAction 𝔖 B] (ρ : Act (Entire F) B)
    (h : ∀ q, q ⫫ ρ → IsUnit (toInt F q) → IsUnit (ρ q + (1 - ρ 1))) :
    ∃ ρ' : Act (𝒪 F) B, (∀ a, ρ' (toInt F a) = ρ a) ∧ ∀ g : 𝔖, g • ρ = ρ → g • ρ' = ρ' := by
  have i : IsIdempotentElem (ρ 1) := ρ.apply_mul_one 1
  let f : Entire F →+* i.Corner := .mk' ⟨⟨fun a => ⟨ρ a, ρ a, by simp⟩, rfl⟩, fun a b => Subtype.ext (map_mul ρ a b)⟩ fun a b => Subtype.ext (map_add ρ a b)
  have U (q) (u : IsUnit (toInt F q)) : IsUnit (f q) := by
    obtain ⟨g, p⟩ := exists_apart_copy q ρ
    obtain ⟨θ, w, -, e⟩ := (entire F).serves g ∅ (fun _ => q) countable_empty (by simp)
    obtain ⟨t, k⟩ := (w.map (entire F).ofConst).map f
    rw [← t.isUnit_units_mul, k, ← map_mul, e 0, map_mul, ← k, Units.isUnit_mul_units]
    obtain ⟨y, A, B⟩ := isUnit_iff_exists.1 (h _ p (by simpa))
    refine isUnit_iff_exists.2 ⟨⟨_, y, rfl⟩, Subtype.ext (?_ : ρ _ * (_ * y * _) = ρ 1), Subtype.ext (?_ : _ * y * _ * ρ _ = ρ 1)⟩
    · simpa [← mul_assoc, mul_add, mul_sub] using congrArg (ρ 1 * · * ρ 1) A
    · simpa [mul_assoc, add_mul, sub_mul] using congrArg (ρ 1 * · * ρ 1) B
  obtain ⟨G, e, -⟩ := (red (E := F)).special.exists_ringHom f fun q u => U q (isUnit_red.1 (red.special_coe (toInt F q) ▸ u))
  obtain ⟨H, e⟩ : ∃ H : 𝒪 F →ₙ+* B, ∀ a, H (toInt F a) = ρ a :=
    ⟨.comp (β := i.Corner) ⟨⟨fun a => a.1, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      (G.comp (Subring.inclusion fun _ => mem_red.2 : integers F →+* _)).toNonUnitalRingHom, fun a => congrArg Subtype.val (e a)⟩
  have k (g : 𝔖) (o : g • ρ = ρ) (a) : H (g • a) = g • H a := by
    have k (q) : H (g • toInt F q) = g • H (toInt F q) := by rw [← map_smul, e, e, Act.smul_eq_iff.1 o]
    obtain ⟨p, q, ⟨u, c⟩, d⟩ := a.exists_entire
    have := congrArg (· * H (g • ↑u⁻¹)) (k p)
    simp only [← d, map_mul, smul_mul', ← k q] at this
    simp only [← c, mul_assoc, ← map_mul, ← smul_mul', u.mul_inv, mul_one] at this
    rw [this, show H (g • 1) = g • H 1 from k 1, ← smul_mul', ← map_mul, mul_one]
  exact ⟨⟨H, let ⟨S, c, l⟩ := exists_lies ρ; ⟨S, c, fun g h => k g (l.fixed h)⟩⟩, e, fun g o => Act.smul_eq_iff.2 (k g o)⟩

end QuaternionForms
