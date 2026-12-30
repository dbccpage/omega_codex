import Gln.GaussianModel.Foundations.Motives.Crossings.Main

noncomputable section
namespace QuaternionForms.Global.Export.Crossing
open GaussianFoundations Lin.Sub Sheaf Places Filter Topology MeasureTheory
open Set (Ioi)
open scoped ENNReal Classical
variable {Λ : Lin} [World Λ] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {F F' H : Λ.Sheaf ι} {G G' : Λ.Sheaf κ} {I J : Λ.Sheaf Unit}

def area (F : Λ.Sheaf ι) : ℝ≥0∞ := ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tail F v a)

theorem corank_eq_zero_of_sat_eq_top (s : sat F = ⊤) : sheafCorank F = 0 := by simp [sheafCorank, s]
theorem area_eq (s : sat F = ⊤) : area F = .ofReal (height F - hid F) := by simp [area, ← lintegral_tail, corank_eq_zero_of_sat_eq_top s]

theorem area_le (h : ∀ᵐ v, ∀ a > 0, tail F v a ≤ tail G v a) : area F ≤ area G :=
  lintegral_mono_ae (h.mono fun _ h => setLIntegral_mono' measurableSet_Ioi fun a p => ENNReal.ofReal_le_ofReal (h a p))

def mixed (F : Λ.Sheaf ι) (G : Λ.Sheaf κ) : Λ.Sheaf (ι × κ) := F.left κ ⊔ G.right ι

theorem sat_mixed (s : sat F = ⊤) : sat (mixed F G) = ⊤ := by simp [mixed, s]
theorem mixed_mono (l : G ≤ G') : mixed F G ≤ mixed F G' := by unfold mixed; gcongr
theorem tail_mixed (d : Sheaf.Apart F G) (v a) : tail (mixed F G) v a = tail F v a * tail G v a := Places.tail_left_sup_right d v a

theorem height_mixed_le (s : sat F = ⊤) (z : hid F = 0) (d : Sheaf.Apart F G) (d' : Sheaf.Apart F G')
    (h : ∀ᵐ v, ∀ a > 0, 0 < tail F v a → tail G v a ≤ tail G' v a) : height (mixed F G) ≤ height (mixed F G') := by
  have l : hid (mixed F G) ≤ hid (F.left κ) := hiddenLength_anti le_sup_left (by simp [s])
  rw [← product_top, hiddenDegree_product (by simp), z, hiddenLength_top] at l
  have := area_le (F := mixed F G) (G := mixed F G') <| h.mono fun v h a p => by
    rw [tail_mixed d, tail_mixed d']
    obtain e | q := (tail_nonneg F v a).eq_or_lt
    · simp [← e]
    · grw [h a p q]
  rw [area_eq (sat_mixed s), area_eq (sat_mixed s), ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hiddenDegree_le_height _))] at this
  linarith [hiddenDegree_nonneg (mixed F G')]

theorem hiddenLength_eq_zero {U : Λ.Sub κ} (s : sat F = ⊤) (t : sat G = ⊤) (b : Bdl U) (r : rk U < Nat.card κ) (d : Sheaf.Apart F (sheaf U))
    (d' : Sheaf.Apart F G) (e : mixed F (sheaf U) = mixed F G) : hid F = 0 := by
  have := Fintype.ofFinite κ
  let I : Λ.Sheaf Unit := inter fun k : κ => G.comap (.ofEntries fun j _ => if k = j then 1 else 0)
  have i : sat I = ⊤ := by ext; simp [I, t]
  have l : I.pow κ ≤ G := fun x m => by
    simp only [mem_pow, I, mem_inter, Lin.Sub.mem_comap] at m
    convert sum_mem (t := .univ) fun k _ => m k k
    ext; simp
  have z := Places.hiddenLength_sup_pow (I := I) (F := F.left κ) (by have := d'.symm; unfold I; apart)
  rw [corank_eq_zero_of_sat_eq_top i, corank_eq_zero_of_sat_eq_top (F := F.left κ) (by simp [s]), show I.pow (ι × κ) = (I.pow κ).right ι by ext; simp] at z
  have m := hiddenLength_anti (mixed_mono (F := F) l) (by simp [sat_mixed s])
  have k := hiddenDegree_sup_add_inf (pure_sheaf_right b d).symm
  have p := hiddenDegree_product d; have q := hiddenDegree_product (F := F) (G := (⊤ : Λ.Sheaf κ)) (by simp)
  have q' := hiddenDegree_product (F := (⊤ : Λ.Sheaf ι)) (G := sheaf U) (by simp)
  simp only [product_sheaf d, tens, product_top, top_product, sat_sheaf b, s, hiddenLength_top, Lax.map_top, rk_top] at p q q'
  rw [← e] at m; unfold mixed at m
  nlinarith [hiddenDegree_nonneg F]

def Almost (H F : Λ.Sheaf ι) : Prop := ∀ᵐ v, ∀ a, lenTo (H ⊔ F) v a ≤ lenTo F v a

namespace Almost

theorem of_le (l : H ≤ F) : Almost H F := by simp [Almost, l]

theorem sup (h : Almost H F) (k : Almost F' F) : Almost (H ⊔ F') F := by
  filter_upwards [h, k] with v h k a
  have := lenTo_sup_sub_le (le_sup_right : F ≤ H ⊔ F) F' v a
  rw [sup_right_comm, sup_comm F] at this; linarith [h a, k a]

theorem area_le (h : Almost H F) : area F ≤ area H := Crossing.area_le <| h.mono fun v h a _ => by
  have := (tail_add_eq_iff (F := H ⊔ F) (G := ⊤) (F' := F) (G' := ⊤) v).2 (fun a => by rw [(h a).antisymm (lenTo_mono le_sup_right v le_rfl)]) a
  linarith [tail_anti (le_sup_left : H ≤ H ⊔ F) v a]

theorem of_onto {X : Λ.Sub κ} {Y : Λ.Sub μ} {f : Mat μ κ} {g : Mat κ ι} (x : Bdl X) (y : Bdl Y) (l : Y.map f ≤ X)
    (h : ∀ v, rk X ≤ rk ((val v Y).map f)) (m : ((sheaf Y).map f).map g ≤ F) : Almost ((sheaf X).map g) F := by
  have le : (sheaf Y).map f ≤ sheaf X := le_sheaf x (by simpa [sat_sheaf y])
  filter_upwards [ae_tail_zero ((sheaf Y).map f)] with v e a
  obtain p | p := le_total a 0
  · simp [lenTo_of_nonpos p]
  have k := lenTo_sup_sub_le (Lin.Sub.map_mono g le) F v a
  have n := le_lenTo ((sheaf Y).map f) v p
  rw [sup_eq_right.2 m] at k; rw [e, share_map _ _ y] at n
  nlinarith [lenTo_map_le g le v a, lenTo_sheaf x v p, h v]

end Almost

def laplace (I : Λ.Sheaf Unit) (v : Λ.Place) : ℝ≥0∞ := ∫⁻ e, EReal.exp (-e) ∂law I v

theorem measurable_exp : Measurable fun e : ℝ≥0∞ => EReal.exp (-e) := by fun_prop

@[simp] theorem laplace_move (g) : laplace (move g I) = laplace I := by ext; simp [laplace, law_move]
theorem laplace_le_one (I : Λ.Sheaf Unit) (v) : laplace I v ≤ 1 := lintegral_le_const (by simp [EReal.coe_ennreal_nonneg])

@[fun_prop] theorem continuous_laplace : Continuous (laplace I) := by
  have l (e : ℝ≥0∞) : EReal.exp (-e) < ∞ := lt_of_le_of_lt (b := 1) (by simp [EReal.coe_ennreal_nonneg]) (by simp)
  have := continuous_law I (g := fun e => (EReal.exp (-e)).toReal)
    (ENNReal.continuousOn_toReal.comp_continuous (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal.neg) fun e => (l e).ne)
  refine (ENNReal.continuous_ofReal.comp this).congr fun v => ?_
  rw [Function.comp, integral_toReal measurable_exp.aemeasurable (.of_forall l)]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (laplace_le_one I v))

theorem laplace_mul (d : Sheaf.Apart I J) (v) : laplace (I * J) v = laplace I v * laplace J v := by
  rw [laplace, law_mul d, Measure.lintegral_conv measurable_exp, laplace, laplace,
    ← lintegral_lintegral_mul measurable_exp.aemeasurable measurable_exp.aemeasurable]
  congr! 4 with a b
  rw [← EReal.exp_add, EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp)]; rfl

theorem laplace_lt {v} (h : 0 < tail I v 0) : laplace I v < 1 := by
  simpa [laplace] using lintegral_strict_mono_of_ae_le_of_ae_lt_on (μ := law I v) (f := fun e => EReal.exp (-e)) (g := 1) aemeasurable_const
    (ne_top_of_le_ne_top (by simp) (laplace_le_one I v)) (.of_forall (by simp [EReal.coe_ennreal_nonneg])) (s := Ioi 0)
    (fun e => by simp [tail, Measure.real, e] at h) (.of_forall fun _ m => by simpa using m)

theorem le_laplace (I : Λ.Sheaf Unit) (v) {a} (p : 0 ≤ a) : .ofReal (1 - tail I v a) ≤ .ofReal (Real.exp a) * laplace I v := by
  rw [tail, ← probReal_compl_eq_one_sub measurableSet_Ioi, ofReal_measureReal, laplace, ← lintegral_const_mul _ measurable_exp]
  refine meas_le_lintegral₀ (by fun_prop) fun e m => ?_
  have : (e : EReal) ≤ a := by simpa [p] using EReal.coe_ennreal_le_coe_ennreal_iff.2 (not_lt.1 m)
  grw [← EReal.exp_monotone (EReal.neg_le_neg_iff.2 this), ← EReal.exp_coe, ← EReal.exp_add]; norm_cast; simp

theorem exists_power (I : Λ.Sheaf Unit) (s : sat G = ⊤) (c : ℝ) {ε : ℝ≥0∞} (p : 0 < ε) : ∃ n : ℕ, ∀ {ι : Type} [Finite ι] (F : Λ.Sheaf ι) J,
    Sheaf.Apart J F → (∀ v, laplace J v ≤ laplace I v ^ n) → (∀ᵐ v, ∀ a, 0 < tail F v a → 0 < tail I v 0 ∧ tail F v a ≤ c * tail G v a) →
      area F ≤ area (F ⊔ J.pow ι) + ε := by
  let f (n : ℕ) (x : Λ.Place × ℝ) : ℝ≥0∞ :=
    if laplace I x.1 < 1 then .ofReal c * .ofReal (tail G x.1 x.2) * min 1 (.ofReal (Real.exp x.2) * laplace I x.1 ^ n) else 0
  have := (continuous_laplace (I := I)).measurable
  have m n : Measurable (f n) := .ite (measurableSet_lt (by fun_prop) (by simp)) (by fun_prop) (by simp)
  have t := tendsto_lintegral_of_dominated_convergence (μ := volume.prod (volume.restrict (Ioi 0))) (f := fun _ => 0)
    (fun x => .ofReal c * .ofReal (tail G x.1 x.2)) m (fun n => .of_forall fun x => by
      unfold f; split; exacts [mul_le_of_le_one_right' (by simp), by simp])
    (by rw [lintegral_const_mul' _ _ (by simp), lintegral_prod _ (by fun_prop)]; change _ * area G ≠ _; rw [area_eq s]; finiteness)
    (.of_forall fun x => by
      unfold f; split
      · simpa using ENNReal.Tendsto.const_mul (a := .ofReal c * .ofReal (tail G x.1 x.2)) ((tendsto_const_nhds (x := 1)).min
          (ENNReal.Tendsto.const_mul (a := .ofReal (Real.exp x.2)) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ‹_›) (by simp))) (.inr (by finiteness))
      · simp)
  obtain ⟨n, l⟩ := (t.eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨n, fun F J d k h => ?_⟩
  grw [← l, lintegral_prod _ (m n).aemeasurable, area, area, ← lintegral_add_right _ (m n).lintegral_prod_right']
  refine lintegral_mono_ae (h.mono fun v h => ?_)
  rw [← lintegral_add_left (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun a p => ?_
  obtain e | q := (tail_nonneg F v a).eq_or_lt
  · simp [← e]
  simp only [f, laplace_lt (h a q).1, ite_true]
  grw [← k, ← le_laplace J v p.out.le, min_eq_right (by simp), ← ENNReal.ofReal_mul' (by simp), ← (h a q).2, tail_sup_pow d,
    ← ENNReal.ofReal_mul q.le, ← ENNReal.ofReal_add_le]
  simp [← mul_add]

end QuaternionForms.Global.Export.Crossing
