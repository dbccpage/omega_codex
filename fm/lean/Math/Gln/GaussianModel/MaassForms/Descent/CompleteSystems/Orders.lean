import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.Powers
import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.FactorRemoval
import Gln.GaussianModel.Foundations.Places.QuotientProducts

noncomputable section
namespace Maass.Descent.Systems
open GaussianFoundations Lin.Sub Sheaf Places MeasureTheory Set Real
open scoped ENNReal Finset

section
variable {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ}

def decay (s : ℝ) (t : ℝ≥0∞) : ℝ := if t = ∞ then 0 else exp (-s * t.toReal)
def cut (a : ℝ) (t : ℝ≥0∞) : ℝ := (min t (.ofReal a)).toReal

theorem decay_nonneg (s t) : 0 ≤ decay s t := by unfold decay; positivity

theorem integrable_decay (p : 0 ≤ s) : Integrable (decay s) μ := by
  refine .of_bound (Measurable.ite (measurableSet_singleton _) (by fun_prop) (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun t => ?_)
  cases t <;> simp [decay]; positivity

theorem integrable_cut (a) : Integrable (cut a) μ :=
  .of_bound (Measurable.aestronglyMeasurable (by unfold cut; fun_prop)) (ENNReal.ofReal a).toReal (.of_forall fun t => by simp [cut])

theorem integral_decay_conv (p : 0 ≤ s) : ∫ t, decay s t ∂μ ∗ ν = (∫ t, decay s t ∂μ) * ∫ t, decay s t ∂ν := by
  have e x y : decay s (x + y) = decay s x * decay s y := by
    cases x <;> cases y <;> simp [decay, ← exp_add, ENNReal.toReal_add]; ring
  simp only [integral_conv (integrable_decay p), e, integral_const_mul, integral_mul_const]

theorem lower_tail {p : ℕ} {e m τ β a x : ℝ} (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β ≤ 1) (a0 : 0 ≤ a) (x0 : 0 ≤ x) (eμ : μ.real univ = e)
    (eν : ν.real univ = e ^ p) (h : ∫ t, decay (β / τ) t ∂ν = (∫ t, decay (β / τ) t ∂μ) ^ p) (mean : ∫ t, cut τ t ∂μ = e * m)
    (l : a - x ≤ p * (1 - β) * m) : a * e ^ p - ∫ t, cut a t ∂ν ≤ (x + τ / β) * e ^ p := by
  have s0 := div_pos β0 τ0
  have e0 : 0 ≤ e := eμ ▸ measureReal_nonneg
  have one : ∫ t, decay (β / τ) t ∂μ ≤ e * exp (-(β / τ * (1 - β) * m)) := by
    have := integral_mono (μ := μ) (g := fun _ => (1 : ℝ)) ((integrable_decay s0.le).add ((integrable_cut τ).const_mul (β / τ * (1 - β))))
      (by simp) fun t => by
        have c : β / τ * (1 - β) * τ = β * (1 - β) := by field_simp
        cases t with
        | top => simp [decay, cut, τ0.le]; nlinarith
        | coe t =>
          have k := RiemannRochFamily.exp_neg_mul_le_max t.coe_nonneg τ0 β0
          rw [← sub_self τ, max_sub_sub_left] at k
          simp [decay, cut, ENNReal.toReal_min, τ0.le] at k ⊢; linarith
    rw [integral_add' (integrable_decay s0.le) ((integrable_cut τ).const_mul _), integral_const_mul, mean] at this
    grw [← add_one_le_exp]; simp [eμ] at this; linarith
  have := integral_mono (μ := ν) (f := fun _ => a - x) (by simp)
    ((integrable_cut a).add ((integrable_decay s0.le).const_mul (τ / β * exp (β / τ * (a - x))))) fun t => by
      have pos := mul_nonneg (by positivity : 0 ≤ τ / β * exp (β / τ * (a - x))) (decay_nonneg (β / τ) t)
      obtain k | k := le_or_gt (.ofReal a) t
      · simp only [Pi.add_apply, cut, min_eq_right k, ENNReal.toReal_ofReal a0]; linarith
      · simp only [Pi.add_apply, cut, min_eq_left k.le, decay, k.ne_top, ↓reduceIte, mul_assoc, ← exp_add]
        grw [← add_one_le_exp]; field_simp; linarith
  rw [integral_add' (integrable_cut a) ((integrable_decay s0.le).const_mul _), integral_const_mul, h, integral_const, eν, smul_eq_mul] at this
  have k : exp (β / τ * (a - x)) * (∫ t, decay (β / τ) t ∂μ) ^ p ≤ e ^ p := by
    have : 0 ≤ ∫ t, decay (β / τ) t ∂μ := integral_nonneg (decay_nonneg _)
    grw [one, l]
    rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))
  linarith [mul_le_mul_of_nonneg_left k (div_pos τ0 β0).le]

end

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {V C W E : Ω.Sub Unit} {U S : Set Site} {g : ℕ → Equiv.Perm Site} {v : Ω.Place}

def orders (C V : Ω.Sub Unit) (v : Ω.Place) : Measure ℝ≥0∞ :=
  (law (sheaf C ⊔ sheaf V) v).restrict (Ioi 0) + (1 - rk V - tail (sheaf C ⊔ sheaf V) v 0).toNNReal • .dirac 0

instance : IsFiniteMeasure (orders C V v) := by unfold orders; infer_instance

theorem orders_Ioi (a) : (orders C V v).real (Ioi (.ofReal a)) = tail (sheaf C ⊔ sheaf V) v a := by simp [orders, tail, Measure.real]

theorem orders_univ (b : Bdl V) : (orders C V v).real univ = 1 - rk V := by
  have := tail_anti (le_sup_right (a := sheaf C) (b := sheaf V)) v 0
  rw [tail_sheaf, sheafCorank_sheaf b] at this
  simp [tail] at this
  rw [orders, measureReal_add_apply]; simp [tail, this]

theorem law_eq_orders (b : Bdl V) : law (sheaf C ⊔ sheaf V) v = orders C V v + (rk V).toNNReal • .dirac 0 := by
  refine ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 ?_) fun a _ => ?_ <;> rw [measureReal_add_apply]
  · simp [orders_univ b]
  · rw [orders_Ioi]; simp [tail, Measure.real]

theorem integral_cut {a} (p : 0 ≤ a) : ∫ t, cut a t ∂orders C V v = a - lenTo (sheaf C ⊔ sheaf V) v a := by
  unfold cut
  rw [integral_toReal (by fun_prop) (by simp), lintegral_min_eq, ENNReal.toReal_ofReal (by positivity), lenTo_eq _ _ p]
  simp [orders_Ioi]

theorem orders_mul (c : On U C) (o : On U V) (e : On Uᶜ E) (w : On Uᶜ W) (bC : Bdl C) (bV : Bdl V) (bE : Bdl E) (bW : Bdl W) :
    orders (C ⊓ E) (V ⊔ W) v = orders C V v ∗ orders E W v := by
  have i : Indep V W := ⟨U, o, w⟩
  refine ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 ?_) fun a _ => ?_
  · rw [orders_univ (Class.sup _ bV bW), Measure.conv, map_measureReal_apply (by fun_prop) .univ, preimage_univ, ← univ_prod_univ,
      measureReal_prod_prod, orders_univ bV, orders_univ bW, corank_sup i]
  apply lies_sheaf at c; apply lies_sheaf at o; apply lies_sheaf at e; apply lies_sheaf at w
  have s : Sheaf.Apart (sheaf C ⊔ sheaf V) (sheaf E ⊔ sheaf W) := by apart
  have t := tail_product_sup s (by apart) (by apart) bV bW le_sup_right le_sup_right v a
  have l (F : Ω.Sheaf Unit) : (F.left Unit).reindex (.punitProd Unit) = F := by ext; simp [Unique.forall_iff]
  have r (F : Ω.Sheaf Unit) : (F.right Unit).reindex (.punitProd Unit) = F := by ext; simp
  have k : (sheaf C ⊔ sheaf V) * (sheaf E ⊔ sheaf W) ⊔ sheaf V ⊔ sheaf W = sheaf (C ⊓ E) ⊔ sheaf (V ⊔ W) := by
    rw [Apart.sup_mul (by apart) (by apart), Apart.mul_sup (by apart) (by apart), sheaf_mul (by apart), sheaf_mul (by apart),
      sheaf_mul (by apart), sheaf_inf bC bE, sheaf_sup_indep i bV bW]
    order
  rw [← tail_reindex (.punitProd Unit), reindex_sup, reindex_sup, l, r, ← Sheaf.smul_def, ← Sheaf.mul_def, k] at t
  rw [orders_Ioi, t, ← orders_Ioi, ← orders_Ioi, tail, Places.law_product s, law_eq_orders bV, law_eq_orders bW]
  simp only [Measure.conv_add, Measure.add_conv, Measure.coe_nnreal_smul_apply, ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_smul_right]
  simp [Measure.real, ENNReal.toReal_add, ENNReal.mul_eq_top]; ring

theorem integral_decay_power (c : Copies ∅ S g) (oC : On S C) (oV : On S V) (bC : Bdl C) (bV : Bdl V) {s} (p : 0 ≤ s) (d) :
    ∫ t, decay s t ∂orders (source g d C) (power g d V) v = (∫ t, decay s t ∂orders C V v) ^ #d := by
  induction d using Finset.induction with
  | empty =>
    have : law (⊤ : Ω.Sheaf Unit) v = .dirac 0 := by simpa using law_sheaf (Class.top Bdl (ι := Unit)) v
    simp [source, power, orders, this, restrict_dirac, decay]
  | insert i d n ih =>
    have e : orders (perm (g i) C) (perm (g i) V) v = orders C V v := by simp only [orders, ← move_sheaf, ← Hom.map_sup, law_move, tail_move, Emb.rk_eq]
    rw [power_insert, source_insert, orders_mul (On.image oC _) (On.image oV _) (on_source oC (copies_off c n)) (on_power oV (copies_off c n))
      (by simpa) (by simpa) (Class.finsetInf _ (by simp [bC])) (Class.finsetSup _ (by simp [bV])), integral_decay_conv p, ih, e]
    simp [n, pow_succ']

theorem van_power_le {I : Ω.Sheaf Unit} {J : Ω.Place → ℝ} {θ β R : ℝ} {d} (h : IsIdeal J) (c : Copies ∅ S g) (oC : On S C) (oV : On S V)
    (bC : Bdl C) (bV : Bdl V) (e : ∀ v a, tail (sheaf C ⊔ sheaf V) v a = (1 - rk V) * θ * tail I v a) (β0 : 0 < β) (β1 : β ≤ 1) (R0 : 0 ≤ R)
    (l : R ≤ #d * ((1 - β) * θ)) :
    van (fun v => R * J v) (source g d C) (power g d V) ≤ (R * lenMod J I + (∫ v, J v) / β) * (1 - rk V) ^ #d := by
  have b : Bdl (power g d V) := Class.finsetSup _ (by simp [bV])
  have i := (h.mul R0).1
  have j := (integrable_lenTo I h.1).const_mul R
  rw [van, lenMod_sub i, lenMod, ← integral_const_mul, ← integral_div, ← integral_add j (h.1.div_const _), ← integral_mul_const]
  refine integral_mono_ae ((integrable_lenTo _ i).sub (integrable_lenTo _ i)) ((j.add (h.1.div_const _)).mul_const _) ?_
  filter_upwards [h.2] with v (p : 0 ≤ J v)
  obtain z | pos := p.eq_or_lt
  · simp [← z]
  have a0 := mul_nonneg R0 p
  have := lower_tail (a := R * J v) (x := R * lenTo I v (J v)) (m := θ * ∫ b in Ioc 0 (J v), tail I v b) pos β0 β1 a0
    (mul_nonneg R0 (by simp)) (orders_univ bV) ((orders_univ b).trans (corank_power c oV))
    (integral_decay_power (v := v) c oC oV bC bV (by positivity) d)
    (by simp [integral_cut p, lenTo_eq _ _ p, e, integral_const_mul, mul_assoc]) (by
      have := mul_le_mul_of_nonneg_right l (integral_nonneg (μ := volume.restrict (Ioc 0 (J v))) (tail_nonneg I v))
      simp [lenTo_eq _ _ p]; linarith)
  rw [integral_cut a0] at this
  rw [← corank_power c oV] at this ⊢
  rw [lenTo_sheaf b _ a0]; linarith

end Maass.Descent.Systems
