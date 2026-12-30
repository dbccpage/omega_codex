import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms Frames Matrix
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {D E F : Divisor n}

theorem Wall.exists_eq [n.AtLeastTwo] (l : Wall n) : ∃ (b : SL(n, ℚ_[ℓ])) (k : _) (i : _), b • coord k i = l := by
  obtain ⟨i, z : _ ≠ (0 : ℚ_[ℓ])⟩ := Function.ne_iff.1 l.ne_zero
  have := Fin.nontrivial_iff_two_le.2 (Nat.AtLeastTwo.prop (n := n))
  obtain ⟨j, h⟩ := exists_ne i
  obtain ⟨b, e⟩ : ∃ b : SL(n, ℚ_[ℓ]), b.1 *ᵥ Pi.single i 1 = l.form :=
    ⟨⟨updateCol 1 i l.form * diagonal (Pi.mulSingle j (l.form i)⁻¹), by simp [← cramer_apply, z]⟩, by ext; simp [h.symm]⟩
  by_cases k : l.side = 0
  · exact ⟨b, l.side, i, Wall.ext rfl (by simp only [form_smul, mat, coord_side, k, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte]; exact e)⟩
  · exact ⟨b.transpose⁻¹, l.side, i, Wall.ext rfl (by simp only [form_smul, mat, coord_side, k, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, inv_inv]; exact e)⟩

theorem Frames.Vertex.exists_of_part {Y : Frames n K} (v : Y.Vertex) [v.Good] {a} (p : 0 ≤ E) (c : S.Countable) (m : a ∈ Y.forms F) (o : Off S a)
    (h : ∀ g : Equiv.Perm Site, Off Y.sites (g • a) → ∀ G, (Y.act G (F + G) (g • a)).range ≤ Y.part (F + G) E) :
    ∃ b ∈ Y.forms (F - E), Off S b ∧ b =ᶠ[Y.large] a := by
  obtain ⟨t, i⟩ := (v.eventually_integral m).exists
  obtain ⟨b, k, e⟩ := v.exists_sum_of_parts (fun _ : Unit => p) c i (.mul .pw o) fun g o G _ => by
    rw [Finset.sup_const Finset.univ_nonempty]
    refine le_inf (v.act_le_lattice (by simpa using i.perm g) o) (span_le_iff.1 ?_)
    have e : g • (pw t * a) = pw t * g • a := funext fun y => by simp [(Bop.on_power (K := K) ∅ t).fixed]
    have o : Off Y.sites (g • a) := fun y => by rw [e] at o; simpa using ((Bop.on_power _ t).of_mul_eq_one (Bop.power K t).mul_inv).mul (o y)
    rw [e, (Acts.of_mem (Y.perm_mem g m) o).act_power_mul, act_comp, act_scalarMap, span_twist, span_act]
    exact (Lin.Map.image_mono _ le_top).trans (h g o G)
  refine ⟨_, Y.mul_mem' (Y.const_mem (Bop.power K t)⁻¹.1) (k ()).1.1, .mul (fun _ => (Bop.on_power _ t).of_mul_eq_one (Bop.power K t).mul_inv) (k ()).2, e.mono fun y e => ?_⟩
  exact (Units.inv_mul_eq_iff_eq_mul _).2 (by simpa using e.symm)

theorem Forms.exists_le_weight (Y : Forms n K) (p : 0 ≤ E) : ∃ C, ∀ᶠ y in Y.large, 0 ≤ C + Y.weight y E :=
  (Y.bounded (Y.one_mem p)).imp fun _ h => h.mono fun _ h => (Real.rpow_le_rpow_left_iff Bop.one_lt).1 (by simpa [weight] using h)

namespace Fibre.Toric
variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (b : SL(n, ℚ_[ℓ])) (k : Fin 2) (i : Fin n) {a : Y.Pt → Bop K} {R δ x t : ℝ}

theorem exists_metric_le (r k) : ∃ C, ∀ᶠ y in Y.large, |(T.vertex b r).metric k y| ≤ C := by
  have := Y.gauss.neZero
  have p (l : Wall n) : (0 : Divisor n) ≤ .single l 1 := Finsupp.single_nonneg.2 zero_le_one
  choose C h using fun i : Fin n => Y.exists_le_weight (p (b • Wall.coord k i))
  obtain ⟨B, l⟩ := Finite.exists_le fun i => max (r k i + C i) (-(T.vertex b r).height (.single (.coord k i) 1))
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 h, Y.ord_coord, eventually_all.2 fun i : Fin n => ((T.vertex b r).vanishes_one (p (.coord k i))).2] with y h o c
  obtain ⟨i, z : Y.ord y _ = 0⟩ := (o k).1
  have c := (Real.rpow_le_rpow_left_iff Bop.one_lt).1 (((Real.rpow_zero _).trans norm_one.symm).trans_le (c i))
  simp [List.weight, Forms.weight, z, Pi.single_apply] at c h l
  exact abs_le.2 ⟨by linarith [(l i).2], (T.metric_eq ..).trans_le (ciSup_le fun j => by linarith [(l j).1, h j])⟩

abbrev ray (R : ℝ) : Y.Vertex := T.vertex b (Pi.single k (Pi.single i R))

theorem height_single (r k i x) : (T.vertex b r).height (.single (b • Wall.coord k i) x) = x * r k i := by
  rw [← Finsupp.smul_single_one, map_smul, T.height_eq, smul_eq_mul]

theorem lattice_ray_le (p : 0 ≤ R) (d : 0 < δ) (m : ℕ) (D) : (T.ray b k i R).lattice D ≤
    sub (Y.part D (.single (b • Wall.coord k i) (m * δ))) ⊔ twist (-((m + n) * δ * R)) ((T.vertex b 0).lattice D) := by
  have := Y.gauss.neZero
  have narrow (m : ℕ) (D) (l : Divisor.deg D k ≤ n * δ) : (T.ray b k i R).lattice D ≤ twist (-((m + n) * δ * R)) ((T.vertex b 0).lattice D) := by
    refine (T.lattice_le_twist b _ b 0 D).trans (twist_le_twist (neg_le_neg ?_) le_rfl)
    have e : ⨆ j, (Pi.single i R : Fin n → ℝ) j = R :=
      le_antisymm (ciSup_le fun j => by by_cases j = i <;> simp [*]) (le_ciSup_of_le (Finite.bddAbove_range _) i (by simp))
    rw [Fintype.sum_eq_single k fun _ h => by simp [T.height_eq, h]]
    simp only [T.height_eq, Pi.single_eq_same, Pi.zero_apply, sub_zero, e]
    grw [l]; gcongr; simp
  obtain ⟨N, l⟩ := exists_nat_ge (Divisor.deg D k / δ)
  rw [div_le_iff₀ d] at l
  induction N generalizing m D with
  | zero => exact le_sup_of_le_right (narrow m D (l.trans (by gcongr; simp)))
  | succ N ih =>
    obtain h | h := le_total (Divisor.deg D k) (n * δ); · exact le_sup_of_le_right (narrow m D h)
    obtain _ | m := m
    · exact le_sup_of_le_left (by rw [part_eq (D' := D) (by simp)]; exact inf_le_left)
    have q (j : Fin n) {x : ℝ} (p : 0 ≤ x := by positivity) : (0 : Divisor n) ≤ .single (b • Wall.coord k j) x := Finsupp.single_nonneg.2 p
    refine ((T.graded b _).lattice_eq (k := k) (fun _ => rfl) (fun _ => d.le) (by simpa using h)).trans_le (Finset.sup_le fun j _ => ?_)
    have ih (m) := ih m (D - .single (b • Wall.coord k j) δ) (by push_cast at l; simp; linarith)
    have one := (T.vertex b 0).act_le (D := D - .single (b • Wall.coord k j) δ) (E := D) (t := 0)
      (by simpa [height_single] using (T.vertex b 0).vanishes_one (q j d.le)) .one
    rw [Vertex.lattice_inf_part _ (q j) (sub_add_cancel ..), height_single]
    obtain rfl | e := eq_or_ne j i
    · grw [ih m, act_sup, act_sub, image_part (q j) (q j), act_twist, one, Hom.map_sup, twist_sub, twist_twist, twist_twist, ← Finsupp.single_add]
      exact sup_le_sup (by simp [add_mul]) (twist_le_twist (by simp; linarith) le_rfl)
    · grw [ih (m + 1), act_sup, act_sub, image_part (q j) (q i), act_twist, one, part_anti (q i) (le_add_of_nonneg_right (q j))]
      simp [e]

theorem le_part (p : 0 < x) {M} (h : ∀ R ≥ 0, M ≤ twist (x * R + t) ((T.ray b k i R).lattice D)) : span M ≤ Y.part D (.single (b • Wall.coord k i) x) := by
  have q {x : ℝ} (p : 0 ≤ x) : (0 : Divisor n) ≤ .single (b • Wall.coord k i) x := Finsupp.single_nonneg.2 p
  have key (z) (m : z ∈ Set.Ioo 0 x) : span M ≤ Y.part D (.single (b • Wall.coord k i) z) := by
    obtain ⟨N, pos, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (n * z)).eventually (gt_mem_nhds (sub_pos.2 m.2)))).exists
    obtain ⟨s, w⟩ := within_ball_iff.1 ((T.vertex b 0).bounded D)
    refine span_le_iff.2 (le_of_forall_le_sup_ball (fun u => ?_) (by within [h 0 le_rfl, (T.ray b k i 0).bounded D]))
    obtain ⟨R, p, big⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop (u - t - s))).exists
    have e : N * (z / N) = z := mul_div_cancel₀ _ (by positivity)
    grw [h R p, T.lattice_ray_le b k i p (div_pos m.1 (Nat.cast_pos.2 pos)) N, w, add_mul (N : ℝ), e, Hom.map_sup, twist_sub, twist_ball, twist_ball]
    exact sup_le_sup_left (ball_le_ball (by rw [id] at big; rw [← mul_div_assoc]; linarith)) _
  have r {z} (p : 0 ≤ z) : rk (Y.part D (.single (b • Wall.coord k i) z)) = Y.unit * Divisor.volume (z • -Finsupp.single (b • Wall.coord k i) 1 + D) := by
    rw [part, ← (Acts.one (sub_le_self D (q p))).image_frame, Y.gauss.rk_image_one (sub_le_self D (q p)) le_rfl, Y.rk_frame]; simp [neg_add_eq_sub]
  have c := ((((Divisor.continuous_volume (-Finsupp.single (b • Wall.coord k i) 1) D).tendsto x).const_mul Y.unit).sub_const
    (rk (Y.part D (.single (b • Wall.coord k i) x)))).mono_left (nhdsWithin_le_nhds (s := .Iio x))
  rw [← r p.le, sub_self] at c
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto c (mem_of_superset (Ioo_mem_nhdsLT p) fun z m => ?_)) (exc_nonneg ..))
  exact (excess_mono₃ (key z m) le_rfl).trans (by rw [excess_of_ge₂ (part_anti (q m.1.le) (Finsupp.single_le_single.2 m.2.le)), r m.1.le])

variable [n.AtLeastTwo]

theorem weight_ray (p : 0 ≤ R) (D) : ∀ᶠ y in (T.ray b k i R).mean.full, (T.vertex b 0).weight y D = (T.ray b k i R).height D := by
  have s (k' : Fin 2) : ⨆ j, -(Pi.single k (Pi.single i R) : Fin 2 → Fin n → ℝ) k' j = 0 := by
    have := Fin.nontrivial_iff_two_le.2 (Nat.AtLeastTwo.prop (n := n))
    obtain ⟨j, h⟩ := exists_ne i
    obtain rfl | e := eq_or_ne k' k
    · exact le_antisymm (ciSup_le fun j => by by_cases e : j = i <;> simp [e, p]) (le_ciSup_of_le (Finite.bddAbove_range _) j (by simp [h]))
    · simp [e]
  exact (T.ae_weight b 0 (T.ray b k i R).toList D).mono fun _ e => by simpa [T.height_eq, s] using e

include T

private theorem step {l : Wall n} {C} (p : 0 < x) (c : S.Countable) (h : a ∈ Y.forms (D + .single l x)) (o : Off S a)
    (le : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ (C + Y.weight y D)) : ∃ b ∈ Y.forms D, Off S b ∧ b =ᶠ[Y.large] a := by
  obtain ⟨b, k, i, rfl⟩ := l.exists_eq
  choose B m using T.exists_metric_le b 0
  have z (R) (p : 0 ≤ R) : (T.ray b k i R).Vanishes (D + .single (b • Wall.coord k i) x) (x * R + -(C + ∑ k, |Divisor.deg D k| * B k)) a := by
    refine Vertex.vanishes_of_ae _ h ?_
    filter_upwards [(T.ray b k i R).full_le (le.and (eventually_all.2 m)), T.weight_ray b k i p D] with y l w
    simp only [List.weight, Fin.sum_univ_two] at w
    have e (k : Fin 2) : -(Divisor.deg D k * (T.vertex b 0).metric k y) ≤ |Divisor.deg D k| * B k := by grw [← l.2 k, ← abs_mul, neg_le_abs]
    refine l.1.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le ?_)
    simp only [_root_.map_add, height_single, Pi.single_eq_same, Fin.sum_univ_two]; linarith [e 0, e 1]
  rw [← add_sub_cancel_right D (.single (b • Wall.coord k i) x)]
  exact Y.gauss.exists_of_part (Finsupp.single_nonneg.2 p.le) c h o fun g o G => by
    have := T.le_part b k i p (D := D + .single (b • Wall.coord k i) x + G) (t := -(C + ∑ k, |Divisor.deg D k| * B k))
      (M := (Y.act G _ (g • a)).act ((T.vertex b 0).lattice G)) fun R p =>
        le_trans (act_mono _ ((T.lattice_le (c := 0) ((T.weight_ray b k i p G).mono fun _ e => by rw [e, add_zero])).trans (by simp))) (Vertex.act_le _ (by simpa using (z R p).perm g) o)
    rwa [span_act, Vertex.span_lattice, (Acts.of_mem (Y.perm_mem g h) o).image_frame] at this

theorem exists_integral (c : S.Countable) (h : a ∈ Y.ring) (o : Off S a) (l : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ Y.weight y D) :
    ∃ b, Y.Integral D b ∧ Off S b ∧ b =ᶠ[Y.large] a := by
  obtain ⟨E, p, m⟩ : ∃ E ≥ 0, a ∈ Y.forms (D + E) := let ⟨F, h⟩ := h; ⟨D ⊔ F - D, by simp, Y.forms_mono (by simp) h⟩
  clear h
  induction E using Finsupp.induction₂ generalizing a with
  | zero => exact ⟨a, ⟨by simpa using m, l⟩, o, .rfl⟩
  | add_single w x E s z ih =>
    rw [Finsupp.notMem_support_iff] at s
    have q : 0 ≤ E := fun u => by obtain rfl | e := eq_or_ne w u; exacts [s.ge, by simpa [e] using p u]
    obtain ⟨C, h⟩ := Y.exists_le_weight q
    obtain ⟨b, m, o, e⟩ := step T (C := C) (z.symm.lt_of_le (by simpa [s] using p w)) c (add_assoc D E _ ▸ m) o <|
      (l.and h).mono fun y h => h.1.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by rw [_root_.map_add]; linarith [h.2]))
    exact (ih o ((l.and e).mono fun _ h => h.2 ▸ h.1) q m).imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans e⟩
end Fibre.Toric

end SteinbergForms.Filling
