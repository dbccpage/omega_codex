import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] [Places L] {J E D D' : L.Place → ℝ} {U V : L.Div}

def Regular (J : L.Place → ℝ) : Prop := ∃ I, TendsTo I J

theorem tendsTo_sheaf_sat {I} (h : TendsTo I J) : TendsTo (fun n => sheaf (sat (I n))) (0 : L.Place → ℝ) :=
  tendsTo_of_height_le (integrable_zero ..) .rfl (by simpa [sheafCorank] using h.cork) (by simp) (by simpa using h.hid)
    fun n => by simpa using ht_sat_le_hiddenDegree (I n)

theorem tendsTo_ideal (h : 0 ≤ V) : TendsTo (fun _ => ideal V) (order V) :=
  ⟨integrable_order V, .of_forall (order_nonneg V), by simp [sheafCorank], by simp [lenMod_order h], by simp [height_ideal h, integral_order h]⟩

theorem tendsTo_top : TendsTo (fun _ => ⊤) (0 : L.Place → ℝ) := ⟨integrable_zero .., .rfl, by simp, by simp, by simp⟩

theorem regular_quantile {ι : Type} [Finite ι] {F : L.Sheaf ι} {t} (l : sheafCorank F < t) : Regular (quantile F t) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨_, tendsTo_top.congr (.of_forall fun v =>
      (quantile_nonneg F t v).antisymm (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l.le))))⟩
  obtain ⟨S, c, o⟩ := exists_lies F
  obtain ⟨Φ, h, k, o'⟩ := (Integers.ample (le_refl (Integers.constants L))).exists_packing ι c
  have s := Lies.apart_compl o (lies_sheaf o')
  obtain ⟨g, e⟩ := exists_separate_all (pack (sheaf Φ) F)
  rw [← h.quantile_pack k s]
  exact ⟨_, tendsTo_sorted e (by rw [h.corank_pack_sheaf k s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos))⟩

namespace Regular

theorem integrable (h : Regular J) : Integrable J := h.choose_spec.integrable
theorem nonneg (h : Regular J) : 0 ≤ᵐ[volume] J := h.choose_spec.nonneg
theorem congr (h : Regular J) (e : J =ᵐ[volume] E) : Regular E := h.imp fun _ h => h.congr e
theorem zero : Regular (0 : L.Place → ℝ) := ⟨_, tendsTo_top⟩
theorem sup : Regular J → Regular E → Regular (J ⊔ E) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩
theorem inf : Regular J → Regular E → Regular (J ⊓ E) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.sup k⟩

theorem exists_off (h : Regular J) {S : Set Site} (c : S.Countable) : ∃ I, TendsTo I J ∧ ∀ n, Lies Sᶜ (I n) := by
  obtain ⟨I, h⟩ := h
  obtain ⟨T, t, l⟩ := exists_lies_family I
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, h.move fun _ => g, fun n => Lies.compl (Lies.image (l n) g) d⟩

theorem add (h : Regular J) (k : Regular E) : Regular (J + E) := by
  obtain ⟨I, h⟩ := h
  obtain ⟨S, c, l⟩ := exists_lies_family I
  obtain ⟨I', k, l'⟩ := k.exists_off c
  exact ⟨_, h.mul k fun n => ⟨S, l n, l' n⟩⟩

theorem nsmul (h : Regular J) (n : ℕ) : Regular (n • J) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem of_tendsto {E : ℕ → L.Place → ℝ} (h : ∀ n, Regular (E n)) (i : Integrable J) (p : 0 ≤ᵐ[volume] J)
    (t : Tendsto (fun n => ∫ v, |J v - E n v|) atTop (𝓝 0)) : Regular J := by
  have (n : ℕ) : ∃ I, err (E n) I ≤ 1 / (n + 1) :=
    ⟨_, ((h n).choose_spec.err.eventually_le_const (by positivity)).exists.choose_spec⟩
  choose I e using this
  refine ⟨I, tendsTo_iff_err.2 ⟨i, p, squeeze_zero (by simp) (fun n => (err_le i (h n).integrable _).trans (add_le_add (e n) le_rfl)) ?_⟩⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (t.const_mul 2)

end Regular

def Divisible (J : L.Place → ℝ) : Prop := ∀ c ≥ (0 : ℝ), Regular (c • J)

namespace Divisible

theorem regular (h : Divisible J) : Regular J := by simpa using h 1 zero_le_one
theorem congr (h : Divisible J) (e : J =ᵐ[volume] E) : Divisible E := fun c p => (h c p).congr (e.const_smul c)
theorem zero : Divisible (0 : L.Place → ℝ) := fun _ _ => by simpa using .zero
theorem add (h : Divisible J) (k : Divisible E) : Divisible (J + E) := fun c p => by simpa using (h c p).add (k c p)
theorem smul (h : Divisible J) {a : ℝ} (q : 0 ≤ a) : Divisible (a • J) := fun c p => by simpa [mul_smul] using h _ (mul_nonneg p q)

theorem inf (h : Divisible J) (k : Divisible E) : Divisible (J ⊓ E) := fun c p =>
  ((h c p).inf (k c p)).congr (.of_forall fun _ => (mul_min_of_nonneg _ _ p).symm)

theorem sum {α : Type} {s : Finset α} {J : α → L.Place → ℝ} (h : ∀ a, Divisible (J a)) : Divisible (∑ a ∈ s, J a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun a _ => h a

end Divisible

omit [Sheaves L] [Places L] in
theorem smul_nonneg {c : ℝ} (p : 0 ≤ c) (h : 0 ≤ V) : 0 ≤ c • V := fun x => mul_nonneg p (h x)

theorem divisible_order (h : 0 ≤ V) : Divisible (order V) := fun _ p => ⟨_, (tendsTo_ideal (smul_nonneg p h)).congr (order_smul h p)⟩

variable (L) in
def signed : Submodule ℝ (L.Place → ℝ) where
  carrier := {D | ∃ E, Divisible E ∧ Divisible (E - D)}
  zero_mem' := ⟨0, .zero, by simpa using .zero⟩
  add_mem' := fun ⟨_, e, h⟩ ⟨_, e', h'⟩ => ⟨_, e.add e', by rw [add_sub_add_comm]; exact h.add h'⟩
  smul_mem' c D := fun ⟨E, e, h⟩ => by
    obtain p | p := le_total 0 c
    · exact ⟨_, e.smul p, by rw [← smul_sub]; exact h.smul p⟩
    · exact ⟨_, h.smul (neg_nonneg.2 p), by convert e.smul (neg_nonneg.2 p) using 1; module⟩

theorem Divisible.mem (h : Divisible J) : J ∈ signed L := ⟨J, h, by simpa using .zero⟩

theorem integrable_of_signed : D ∈ signed L → Integrable D := fun ⟨_, e, h⟩ => by
  simpa using e.regular.integrable.sub h.regular.integrable

theorem exists_above {ι : Type} [Finite ι] {D : ι → L.Place → ℝ} (h : ∀ i, D i ∈ signed L) : ∃ E, Divisible E ∧ ∀ i, Divisible (E - D i) := by
  classical
  have := Fintype.ofFinite ι
  choose E e h using h
  refine ⟨∑ i, E i, .sum e, fun i => ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_assoc]
  exact (Divisible.sum e).add (h i)

theorem sup_mem_signed (h : D ∈ signed L) (h' : D' ∈ signed L) : D ⊔ D' ∈ signed L := by
  obtain ⟨E, e, k⟩ := exists_above (D := ![D, D']) (by simp [h, h'])
  exact ⟨E, e, by simpa [sub_sup] using (k 0).inf (k 1)⟩

def signedOrder (V : L.Div) : L.Place → ℝ := order V⁺ - order V⁻

theorem signedOrder_mem (V : L.Div) : signedOrder V ∈ signed L := sub_mem (divisible_order (posPart_nonneg V)).mem (divisible_order (negPart_nonneg V)).mem

theorem signedOrder_sub_of_nonneg (u : 0 ≤ U) (p : 0 ≤ V) : ∀ᵐ v, signedOrder (U - V) v = order U v - order V v := by
  filter_upwards [order_add (posPart_nonneg (U - V)) p, order_add u (negPart_nonneg (U - V))] with v a b
  rw [sub_eq_sub_iff_add_eq_add.1 (posPart_sub_negPart (U - V))] at a
  simp only [signedOrder, Pi.sub_apply]; linarith

theorem signedOrder_of_nonneg (p : 0 ≤ V) : signedOrder V =ᵐ[volume] order V := by
  filter_upwards [signedOrder_sub_of_nonneg (add_nonneg p p) p, order_add p p] with v a b
  simpa [b] using a

theorem signedOrder_add (U V : L.Div) : ∀ᵐ v, signedOrder (U + V) v = signedOrder U v + signedOrder V v := by
  filter_upwards [signedOrder_sub_of_nonneg (add_nonneg (posPart_nonneg U) (posPart_nonneg V)) (add_nonneg (negPart_nonneg U) (negPart_nonneg V)),
    order_add (posPart_nonneg U) (posPart_nonneg V), order_add (negPart_nonneg U) (negPart_nonneg V)] with v h a b
  rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart, a, b, add_sub_add_comm] at h; exact h

theorem signedOrder_neg (V : L.Div) (v) : signedOrder (-V) v = -signedOrder V v := by simp [signedOrder]

theorem signedOrder_sub (U V : L.Div) : ∀ᵐ v, signedOrder (U - V) v = signedOrder U v - signedOrder V v := by
  simpa only [signedOrder_neg, sub_eq_add_neg] using signedOrder_add U (-V)

theorem signedOrder_smul (c : ℝ) (V : L.Div) : ∀ᵐ v, signedOrder (c • V) v = c * signedOrder V v := by
  wlog p : 0 ≤ c
  · simpa [neg_smul c V, signedOrder_neg] using this (-c) V (neg_nonneg.2 (le_of_not_ge p))
  filter_upwards [signedOrder_sub_of_nonneg (smul_nonneg p (posPart_nonneg V)) (smul_nonneg p (negPart_nonneg V)),
    order_smul (posPart_nonneg V) p, order_smul (negPart_nonneg V) p] with v h a b
  rw [← smul_sub c V⁺ V⁻, posPart_sub_negPart, a, b, ← mul_sub] at h; exact h

theorem signedOrder_inf (U V : L.Div) : ∀ᵐ v, signedOrder (U ⊓ V) v = min (signedOrder U v) (signedOrder V v) := by
  have u : 0 ≤ U - U ⊓ V := sub_nonneg.2 inf_le_left
  have w : 0 ≤ V - U ⊓ V := sub_nonneg.2 inf_le_right
  filter_upwards [order_inf u w, signedOrder_of_nonneg u, signedOrder_of_nonneg w, signedOrder_of_nonneg (le_inf u w), signedOrder_sub U (U ⊓ V), signedOrder_sub V (U ⊓ V)]
    with v h a b c d e
  rw [← a, ← b, ← c, d, e, ← inf_sub, sub_self, min_sub_sub_right] at h
  linarith [show signedOrder (0 : L.Div) v = 0 by simp [signedOrder]]

end GaussianFoundations.Motives.GaloisCurveConstruction
