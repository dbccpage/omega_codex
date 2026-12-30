import Gln.GaussianModel.Foundations.Motives.Reductions.Defs
import Gln.GaussianModel.Foundations.Places.QuotientProducts
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {V U : L.Div} {v : L.Place} {a s t c : ℝ}

theorem mem_of_ae_place {α : Type*} [TopologicalSpace α] {f : L.Place → α} {S : Set α} (c : ContinuousAt f v) (k : IsClosed S)
    (h : ∀ᵐ w, f w ∈ S) : f v ∈ S :=
  k.closure_subset (c.continuousWithinAt.mem_closure (Measure.dense_of_ae h v) fun _ m => m)

theorem eq_of_ae_place {α : Type*} [TopologicalSpace α] [T2Space α] {f g : L.Place → α} (c : ContinuousAt f v) (c' : ContinuousAt g v)
    (h : ∀ᵐ w, f w = g w) : f v = g v := mem_of_ae_place (f := fun w => (f w, g w)) (c.prodMk c') isClosed_diagonal h

def ordAt (V : L.Div) : L.Place → ℝ≥0∞ := (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose

@[fun_prop] theorem continuous_ordAt (V : L.Div) : Continuous (ordAt V) :=
  (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose_spec.1
theorem ae_ordAt (V : L.Div) : ∀ᵐ v, ordAt V v = .ofReal (order V v) :=
  (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose_spec.2.mono fun _ => Eq.symm

theorem law_ideal_eq (h : 0 ≤ V) (v : L.Place) : law (ideal V) v = .dirac (ordAt V v) :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => by
    rw [integral_dirac]
    refine eq_of_ae_place (g := fun w => g (ordAt V w)) (continuous_law _ g.continuous).continuousAt (by fun_prop) ?_
    filter_upwards [law_ideal h, ae_ordAt V] with w l e; rw [l, e, integral_dirac]

theorem ordAt_add (h : 0 ≤ V) (k : 0 ≤ U) (v) : ordAt (V + U) v = ordAt V v + ordAt U v := by
  refine eq_of_ae_place (g := fun w => ordAt V w + ordAt U w) (continuous_ordAt _).continuousAt (by fun_prop) ?_
  filter_upwards [order_add h k, ae_ordAt V, ae_ordAt U, ae_ordAt (V + U)] with w a b c d
  rw [b, c, d, a, ENNReal.ofReal_add (order_nonneg ..) (order_nonneg ..)]

theorem ordAt_inf (h : 0 ≤ V) (k : 0 ≤ U) (v) : ordAt (V ⊓ U) v = min (ordAt V v) (ordAt U v) := by
  refine eq_of_ae_place (g := fun w => min (ordAt V w) (ordAt U w)) (continuous_ordAt _).continuousAt (by fun_prop) ?_
  filter_upwards [order_inf h k, ae_ordAt V, ae_ordAt U, ae_ordAt (V ⊓ U)] with w a b c d
  rw [b, c, d, a, ENNReal.ofReal_min]

theorem ordAt_smul (h : 0 ≤ V) (p : 0 ≤ c) (v) : ordAt (c • V) v = .ofReal c * ordAt V v := by
  refine eq_of_ae_place (g := fun w => .ofReal c * ordAt V w) (continuous_ordAt _).continuousAt
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_ordAt V)).continuousAt ?_
  filter_upwards [order_smul h p, ae_ordAt V, ae_ordAt (c • V)] with w a b d
  rw [b, d, a, ENNReal.ofReal_mul p]

theorem hasOrder_iff : HasOrder v V t ↔ 0 ≤ V ∧ 0 ≤ t ∧ ordAt V v = .ofReal t :=
  ⟨fun h => ⟨h.1, h.2, injective_dirac ((law_ideal_eq h.1 v).symm.trans h.law)⟩, fun h => ⟨h.1, h.2.1, h.2.2 ▸ law_ideal_eq h.1 v⟩⟩

theorem hasOrder_toReal (h : 0 ≤ V) (n : ordAt V v ≠ ∞) : HasOrder v V (ordAt V v).toReal := hasOrder_iff.2 ⟨h, by simp [n]⟩

theorem ae_hasOrder (h : 0 ≤ V) : ∀ᵐ v, HasOrder v V (order V v) := (law_ideal h).mono fun _ e => ⟨h, order_nonneg .., e⟩

namespace HasOrder

theorem ordAt (h : HasOrder v V t) : ordAt V v = .ofReal t := (hasOrder_iff.1 h).2.2
theorem unique (h : HasOrder v V s) (k : HasOrder v V t) : s = t := (ENNReal.ofReal_eq_ofReal_iff h.2 k.2).1 (h.ordAt ▸ k.ordAt)
theorem congr (h : HasOrder v V s) (e : s = t) : HasOrder v V t := e ▸ h

protected theorem zero (v : L.Place) : HasOrder v 0 0 := hasOrder_iff.2 ⟨le_rfl, le_rfl, by simpa using ordAt_smul le_rfl le_rfl v⟩

protected theorem add (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V + U) (s + t) :=
  hasOrder_iff.2 ⟨add_nonneg h.1 k.1, add_nonneg h.2 k.2, by rw [ordAt_add h.1 k.1, h.ordAt, k.ordAt, ENNReal.ofReal_add h.2 k.2]⟩

protected theorem smul (h : HasOrder v V t) (p : 0 ≤ c) : HasOrder v (c • V) (c * t) :=
  hasOrder_iff.2 ⟨smul_div_nonneg p h.1, mul_nonneg p h.2, by rw [ordAt_smul h.1 p, h.ordAt, ENNReal.ofReal_mul p]⟩

protected theorem inf (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V ⊓ U) (min s t) :=
  hasOrder_iff.2 ⟨le_inf h.1 k.1, le_min h.2 k.2, by rw [ordAt_inf h.1 k.1, h.ordAt, k.ordAt, ENNReal.ofReal_min]⟩

protected theorem sum {α : Type*} {S : Finset α} {V : α → L.Div} {t : α → ℝ} (h : ∀ i ∈ S, HasOrder v (V i) (t i)) :
    HasOrder v (∑ i ∈ S, V i) (∑ i ∈ S, t i) := by
  induction S using Finset.cons_induction with
  | empty => exact .zero v
  | cons i S m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem le (h : HasOrder v V s) (k : HasOrder v U t) (l : V ≤ U) : s ≤ t := min_eq_left_iff.1 ((inf_eq_left.2 l ▸ h.inf k).unique h)

protected theorem sub (h : HasOrder v V s) (k : HasOrder v U t) (l : U ≤ V) : HasOrder v (V - U) (s - t) := by
  have e := ordAt_add (sub_nonneg.2 l) k.1 v
  rw [sub_add_cancel, h.ordAt, k.ordAt] at e
  exact hasOrder_iff.2 ⟨sub_nonneg.2 l, sub_nonneg.2 (k.le h l), by simp [ENNReal.ofReal_sub _ k.2, e]⟩

protected theorem sup (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V ⊔ U) (max s t) := by
  convert (h.add k).sub (h.inf k) (inf_le_left.trans (le_add_of_nonneg_right k.1)) using 1
  · exact eq_sub_of_add_eq (Subtype.ext (funext fun _ => max_add_min ..))
  · exact eq_sub_of_add_eq (max_add_min ..)

theorem regular (h : HasOrder v V t) (p : 0 < t) : RegularPlace v := ⟨_, (h.smul (inv_nonneg.2 p.le)).congr (inv_mul_cancel₀ p.ne')⟩

theorem tail_ideal (h : HasOrder v V t) (p : 0 ≤ a) : tail (ideal V) v a = if a < t then 1 else 0 := by
  by_cases l : a < t <;> simp [tail, h.law, Measure.real, ENNReal.ofReal_lt_ofReal_iff_of_nonneg p, l]

theorem tail_smul (h : HasOrder v V t) (F : L.Sheaf ι) (p : 0 ≤ a) :
    tail (ideal V • F) v a = if a < t then (Nat.card ι : ℝ) else tail F v (a - t) := by
  rw [tail, law_smul .ideal_left, h.law, Measure.dirac_conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  split_ifs with l
  · rw [← law_real_univ F v]; congr 1
    exact eq_univ_of_forall fun e => ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l).trans_le le_self_add
  · rw [tail]; congr 1; ext e
    rw [mem_Ioi, ENNReal.ofReal_sub _ h.2, ENNReal.sub_lt_iff_lt_left (by simp) (ENNReal.ofReal_le_ofReal (not_lt.1 l))]; rfl

theorem lenTo_smul (h : HasOrder v V t) (F : L.Sheaf ι) (a) : lenTo (ideal V • F) v a = lenTo F v (a - t) := by
  have z {a} (l : a ≤ t) : lenTo (ideal V • F) v a = 0 := by
    rw [lenTo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun b m => by simp [h.tail_smul F m.1.le, m.2.trans_le l]
  obtain l | l := le_total a t
  · rw [z l, lenTo_of_nonpos (sub_nonpos.2 l)]
  rw [← sub_zero (lenTo _ v a), ← z le_rfl, lenTo_sub _ _ h.2 l, lenTo, ← intervalIntegral.integral_of_le (sub_nonneg.2 l), ← sub_self t,
    ← intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_of_le l]
  exact setIntegral_congr_fun measurableSet_Ioc fun b m => by simp [h.tail_smul F (h.2.trans m.1.le), m.1.not_gt]

end HasOrder

theorem RegularPlace.exists_order (r : RegularPlace v) (p : 0 ≤ t) : ∃ V, HasOrder v V t := ⟨_, (r.choose_spec.smul p).congr (mul_one t)⟩

theorem HasOrder.tendsto (h : HasOrder v V t) : Tendsto (fun w => (Motives.ordAt V w).toReal) (𝓝 v) (𝓝 t) := by
  simpa [h.ordAt, h.2, Function.comp_def] using (ENNReal.tendsto_toReal (by simp [h.ordAt])).comp ((continuous_ordAt V).tendsto v)

theorem HasOrder.eventually (h : HasOrder v V t) : ∀ᶠ w in 𝓝 v, HasOrder w V (Motives.ordAt V w).toReal :=
  ((continuous_ordAt V).continuousAt.eventually_ne (by simp [h.ordAt])).mono fun _ => hasOrder_toReal h.1

theorem isOpen_regularPlace : IsOpen {v : L.Place | RegularPlace v} := isOpen_iff_eventually.2 fun _ ⟨_, h⟩ =>
  (h.eventually.and (h.tendsto.eventually_const_lt one_pos)).mono fun _ k => k.1.regular k.2

@[fun_prop] theorem continuous_lenTo_place (F : L.Sheaf ι) {α : Type*} [TopologicalSpace α] {v : α → L.Place} {a : α → ℝ}
    (hv : Continuous v) (ha : Continuous a) : Continuous fun x => lenTo F (v x) (a x) := by
  refine (continuous_prod_of_continuous_lipschitzWith' (fun x : L.Place × ℝ => lenTo F x.1 x.2) (rk (sat F)).toNNReal
    (fun v => .of_dist_le' (abs_lenTo_sub_le F v)) fun a => ?_).comp (hv.prodMk ha)
  have n (e : ℝ≥0∞) : min e (.ofReal (max a 0)) < ∞ := (min_le_right ..).trans_lt ENNReal.ofReal_lt_top
  have c : Continuous fun e : ℝ≥0∞ => (min e (.ofReal (max a 0))).toReal := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun e => (n e).ne
  refine ((continuous_const (y := Nat.card ι * max a 0)).sub (continuous_law F c)).congr fun w => ?_
  have := (lenTo_le_rk F w (le_max_right a 0)).trans (mul_le_mul_of_nonneg_right (rk_le_card _) (le_max_right a 0))
  rw [Pi.sub_apply, integral_toReal (by fun_prop) (.of_forall n), lintegral_min_law F w (le_max_right ..), ENNReal.toReal_ofReal (sub_nonneg.2 this),
    lenTo_max_zero, sub_sub_cancel]

theorem HasOrder.lenTo_sup_add_inf (h : HasOrder v V a) {F G : L.Sheaf ι} (l : (ideal V).pow ι ≤ G) :
    lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a = lenTo F v a + lenTo G v a := by
  have i (F : L.Sheaf ι) := integrable_lenTo F (integrable_order V)
  have e (F : L.Sheaf ι) : ∫ w, lenTo F w (order V w) = _ := lenMod_order h.1 F
  have H := (integral_eq_iff_of_ae_le ((i (F ⊔ G)).add (i (F ⊓ G))) ((i F).add (i G)) (.of_forall fun w => Places.lenTo_sup_add_inf F G w _)).1 (by
    rw [integral_add' (i _) (i _), integral_add' (i _) (i _), e, e, e, e, len_sup_eq, sup_eq_left.2 l]
    have := len_inf_eq F G ((ideal V).pow ι); rw [inf_eq_right.2 l] at this; linarith)
  have k : IsClosed {x : L.Place × ℝ | lenTo (F ⊔ G) x.1 x.2 + lenTo (F ⊓ G) x.1 x.2 = lenTo F x.1 x.2 + lenTo G x.1 x.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have o : (Motives.ordAt V v).toReal = a := by simp [h.ordAt, h.2]
  refine o ▸ mem_of_ae_place (f := fun w => (w, (Motives.ordAt V w).toReal)) (continuousAt_id.prodMk (by rw [ContinuousAt, o]; exact h.tendsto)) k ?_
  filter_upwards [H, ae_ordAt V] with w e o
  simpa [o, order_nonneg] using e

variable {D : PrimeDivisors L Nat.Primes} {p q : Nat.Primes}

structure LiesOver (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (v : L.Place) : Prop where
  pos : 0 < D.ord p v
  hasOrder : HasOrder v (D.div p) (D.ord p v)

theorem ae_liesOver (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, LiesOver D p v := by
  filter_upwards [Integers.ae_order_pos D p, Integers.placesOver_ac D p |>.ae_le (ae_hasOrder (D.div_nonneg p))] with v a b using ⟨a, b⟩

namespace LiesOver
variable (h : LiesOver D p v)
include h

theorem regular : RegularPlace v := h.hasOrder.regular h.pos
theorem smul (k : 0 ≤ c) : HasOrder v (c • D.div p) (c * D.ord p v) := h.hasOrder.smul k

theorem other (n : q ≠ p) : HasOrder v (D.div q) 0 := by
  have := ordAt_inf (D.div_nonneg q) (D.div_nonneg p) v
  rw [D.div_inf n, (HasOrder.zero v).ordAt, h.hasOrder.ordAt, eq_comm] at this
  exact hasOrder_iff.2 ⟨D.div_nonneg q, le_rfl, by simpa [h.pos.not_ge] using this⟩

theorem sum {S : Finset Nat.Primes} {Δ : Nat.Primes → ℝ} (k : ∀ q ∈ S, 0 ≤ Δ q) :
    HasOrder v (∑ q ∈ S, Δ q • D.div q) (if p ∈ S then Δ p * D.ord p v else 0) := by
  refine (HasOrder.sum (t := fun q => if q = p then Δ p * D.ord p v else 0) fun q m => ?_).congr (by simp)
  split_ifs with e
  · exact e ▸ (e ▸ h : LiesOver D q v).smul (k q m)
  · simpa using (h.other e).smul (k q m)

end LiesOver
end GaussianFoundations.Motives
