import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.IncidenceCongruence
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.Gauge

namespace SteinbergForms.Canonical.Model

open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Topology Lifting Cox Poles
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Limit (height_div low_of_height)
open scoped NNReal NNRat

noncomputable section

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site} {a : Y.Germ} {D : Poles n}

omit [NeZero n] in
theorem germ_eq_zero {f} (m : f ∈ Y.ring) : (f : Y.Germ) = 0 ↔ ∀ t, ∀ᶠ y in Y.gauss.mean.ae, Deep t (f y) := by
  refine Germ.coe_eq.trans ⟨fun h t => (h.filter_mono Y.gauss.ae_le).mono fun y e => e ▸ .zero, fun h => ?_⟩
  filter_upwards [eventually_countable_forall.2 fun k : ℕ => ((Y.gauss.vanishes_iff_ae (t := k) m.choose_spec).2 ((h _).mono fun _ => Bop.deep_iff.1)).le] with y l
  exact norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp
    (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))) l)

theorem low_zero (m : a ∈ Y.sec S D.div) : Y.Low 0 a := low_of_height (height_div D) m

theorem low_side (p) (m : a ∈ Y.sec S D.div) : Y.Low (if Z · = p then 0 else 0) a := (low_zero m).mono fun _ => by simp

theorem sec_mono [HasRationals K] (c : S.Countable) : Monotone (Y.cox c).sec := fun D E l _ m =>
  have p : 0 ≤ (E - D).div := by rw [Poles.div, AddMonoidHom.mk'_apply]; exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by simpa using l k i
  Y.mul_mem_sec (S := S) (F := E.div) ⟨1, Fibre.integral_iff.1 (height_div (Y := Y) (E - D) ▸ Y.gauss.vanishes_one p).integral, .one, rfl⟩ m (by simp) |>.imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.trans (one_mul _)⟩

namespace Rationals

variable (R : Rationals Y)

def germs : Subring Y.Germ := R.ring.map (Germ.coeRingHom _)

theorem inv_power_mem (t) : ↑(fun _ : Y.Pt => (Bop.power K t)⁻¹.1) ∈ R.germs := by
  have m (t) : pw t ∈ R.ring := R.scalar_mem t _ rfl
  obtain ⟨h, k, e⟩ := R.solve (I := Unit) (J := Unit) (F := fun _ _ => pw t * pw (-t)) (b := 1) (D := 0) (T := fun _ => .univ)
    (x := fun _ _ => (Bop.power K (-t))⁻¹.1 * (Bop.power K t)⁻¹.1) (by
      rintro _ _ (rfl | ⟨_, rfl⟩)
      exacts [⟨one_mem _, .of_forall fun _ => .one⟩, ⟨mul_mem (m _) (m _), .of_forall fun _ => (Deep.power t).mul (.power (-t))⟩])
    (fun _ => ⟨by simp, by rw [Pi.zero_apply, map_zero]; exact .const (SteinbergRankThree.Bop.deep_zero_iff.1 ((Deep.power_inv (-t)).mul (.power_inv t)))⟩)
    fun _ _ _ => .of_forall fun _ => by simpa [mul_assoc] using Deep.zero
  refine ⟨_, mul_mem (m (-t)) (k ()).1, Germ.coe_eq.2 ((Germ.coe_eq.1 ((germ_eq_zero (f := pw t * pw (-t) * h () - 1) (sub_mem (mul_mem (mul_mem ⟨0, Y.const_mem _⟩ ⟨0, Y.const_mem _⟩)
    ⟨_, (k _).2.mem⟩) (one_mem _))).2 fun t => by simpa using e () t trivial)).mono fun y e => Units.eq_inv_of_mul_eq_one_left ((mul_assoc ..).symm.trans (sub_eq_zero.1 e)))⟩

def Sees (Z : Y.Pt → Bool) : Prop := ∀ p, (if Z · = p then 1 else 0) ∈ R.ring

variable {R}

theorem Sees.solve (sees : R.Sees Z) (c : S.Countable) {I J : Type} [Countable I] [Countable J] (F : I → J →₀ ℤ) (b : I → ℤ) (D : J → Poles n) (p : J → Bool) (t : J → ℝ)
    (rat : a ∈ R.germs) (off : a ∈ Y.germs S) (low : Y.Low 0 a) (pos : ∀ j, 0 ≤ Poles.deg (D j)) (h : ∀ s : Finset I, ∃ x : J → Y.Germ,
      (∀ j, x j ∈ Y.sec ∅ (D j).div ∧ Y.Low (if Z · = p j then t j else 0) (x j)) ∧ ∀ i ∈ s, (F i).linearCombination ℤ x = b i • a) :
    ∃ x : J → Y.Germ, (∀ j, x j ∈ R.germs ∧ x j ∈ Y.sec S (D j).div ∧ Y.Low (if Z · = p j then t j else 0) (x j)) ∧ ∀ i, (F i).linearCombination ℤ x = b i • a := by
  obtain ⟨f, rat, rfl⟩ := rat
  obtain ⟨f', ⟨ring, off⟩, e⟩ := off
  have sum (i) (x : J → Y.Pt → Bop K) : ((F i).mapRange Int.cast Int.cast_zero).sum (fun j f => f * x j) = (F i).linearCombination ℤ x := by
    simp [Finsupp.sum_mapRange_index, Finsupp.linearCombination_apply]
  have coe (i) (x : J → Y.Pt → Bop K) (f) : Germ.coeRingHom Y.large ((F i).linearCombination ℤ x - b i • f) = (F i).linearCombination ℤ (x · : J → Y.Germ) - b i • Germ.coeRingHom _ f := by
    simp only [map_sub, map_zsmul, Finsupp.linearCombination_apply, map_finsuppSum]; rfl
  have equal (i) {x : J → _} (m : ∀ j, Y.Integral (D j).div (x j)) : (F i).linearCombination ℤ (x · : J → Y.Germ) = b i • Germ.coeRingHom _ f ↔
      ∀ t, ∀ᶠ y in Y.gauss.mean.ae, Deep t (((F i).linearCombination ℤ x - b i • f) y) := by
    rw [← sub_eq_zero, ← e, ← coe]
    exact (germ_eq_zero (sub_mem (sum_mem fun j _ => Y.ring.zsmul_mem ⟨_, (m j).mem⟩ _) (zsmul_mem ring _))).trans (forall_congr' fun _ =>
      eventually_congr (((Germ.coe_eq.1 e).filter_mono Y.gauss.ae_le).mono fun y e => by simp only [Pi.sub_apply, Pi.smul_apply, e]; rfl))
  have side (j) {x} (m : Y.Integral (D j).div x) : Y.Low (if Z · = p j then t j else 0) x ↔ ∀ᶠ y in Y.gauss.mean.ae, Deep (t j) ((if Z y = p j then 1 else 0) * x y) :=
    Y.low_coe.trans (eventually_congr ((Y.low_coe.1 (low_zero (S := ∅) ⟨x, m, by simp [Off, Bop.On], rfl⟩)).mono fun y l => by
      split_ifs; exacts [by rw [one_mul]; rfl, iff_of_true l (by rw [zero_mul]; exact .zero)]))
  have int (k : ℤ) : Deep 0 (k : Bop K) := SteinbergRankThree.Bop.deep_zero_iff.2 (IsUltrametricDist.norm_intCast_le_one ..)
  obtain ⟨x, m, k⟩ := R.solve_countable (F := Sum.elim (F · |>.mapRange Int.cast Int.cast_zero) fun j => .single j (if Z · = p j then 1 else 0))
    (b := Sum.elim (b · • f) 0) (T := Sum.elim (fun _ => .univ) ({t ·})) (by
      classical
      rintro (i | i) _ (rfl | ⟨j, rfl⟩)
      · exact ⟨zsmul_mem rat _, (Y.low_coe.1 low).mono fun y l => by simpa using show Deep 0 _ from (int (b i)).mul (show Deep 0 _ from l)⟩
      · simp [int]
      · exact ⟨zero_mem _, .of_forall fun _ => .zero⟩
      · rw [Sum.elim_inr, Finsupp.single_apply]; split
        exacts [⟨sees _, .of_forall fun y => by simpa using int (if Z y = p i then 1 else 0)⟩, ⟨zero_mem _, .of_forall fun _ => .zero⟩]) pos fun s => by
      obtain ⟨x, m, e⟩ := h s.toLeft
      choose y i _ z using (m · |>.1)
      obtain rfl := funext z
      exact ⟨y, i, Sum.rec (fun k l t _ => by rw [Sum.elim_inl, sum]; exact (equal k i).1 (e k (by simpa)) t) fun j _ => by simpa using (side j (i j)).1 (m j).2⟩
  obtain ⟨g, fix, o⟩ := Y.exists_perm_off c (fun _ : Unit => ring) (fun _ => off) fun j => ⟨_, (m j).2.mem⟩
  refine ⟨fun j => ↑(g • x j), fun j => ⟨⟨_, R.smul_mem g (m j).1, rfl⟩, ⟨_, (m j).2.perm g, o j, rfl⟩, ((side j (m j).2).2 (by simpa using k (.inr j))).perm g⟩, fun i => ?_⟩
  have := congrArg (DistribSMul.toAddMonoidHom Y.Germ g).toIntLinearMap ((equal i (m · |>.2)).2 fun t => sum i x ▸ k (.inl i) t trivial)
  rw [Finsupp.apply_linearCombination, map_smul, ← e] at this
  exact this.trans (congrArg (b i • ·) ((congrArg Germ.ofFun (fix ())).trans e))

variable [h : HasRationals K] (R)

def forms (S : Set Site) : Subalgebra ℚ (Y.germs S) := { R.germs.comap (Y.germs S).subtype with
  algebraMap_mem' x := ⟨fun _ => h.out.choose x, by
    change _ ∈ R.ring
    convert R.ring.mul_mem (intCast_mem _ x.num) (R.inv_mem x.den (h.out.choose (x.den : ℚ)⁻¹) (by rw [← map_natCast h.out.choose, ← map_mul]; simp)) using 1
    funext; rw [Pi.mul_apply, Pi.intCast_apply, ← map_intCast h.out.choose, ← map_mul, ← div_eq_mul_inv, Rat.num_div_den], rfl⟩ }

abbrev sec (c : S.Countable) (D : Poles n) : Submodule ℚ (R.forms S) := ((Y.cox c).sec D).comap (R.forms S).val.toLinearMap

theorem monotone (c : S.Countable) : Monotone (R.sec c) := fun _ _ l => Submodule.comap_mono (sec_mono c l)

variable {R}

theorem Sees.exists_closure (sees : R.Sees Z) (c : S.Countable) {ι : Type} [Fintype ι] (u : Finset ι) (D : ι → Poles n) (φ : ι → Val n → ℝ≥0) (p : ι → Bool) (t : ι → ℝ)
    (a : R.forms S) (low : Y.Low 0 a.1.1) (pos : ∀ j, 0 ≤ Poles.deg (D j)) (h : ∀ κ : Loss, ∃ x : ι → Y.germs S,
      (∀ j, x j ∈ above (Y.cox c).sec (D j) ((κ.1 : ℝ≥0) • φ j) ∧ Y.Low (if Z · = p j then t j else 0) (x j)) ∧ ∑ j ∈ u, x j = a) :
    ∃ x : ι → R.forms S, (∀ j, x j ∈ Cox.closure (R.sec c) (D j) (φ j) ∧ Y.Low (if Z · = p j then t j else 0) (x j).1.1) ∧ ∑ j ∈ u, x j = a := by
  choose next s within cover using fun l : ι × Loss => exists_finset_loss (sec_mono (Y := Y) c) (D l.1) (φ l.1) l.2
  obtain ⟨x, m, e⟩ := sees.solve c (I := Option (ι × Loss)) (J := ι ⊕ Σ l, s l)
    (·.elim (∑ j ∈ u, .single (.inl j) 1) fun l => .single (.inl l.1) 1 - ∑ e, .single (.inr ⟨l, e⟩) 1) (·.elim 1 0)
    (Sum.elim D fun e => D e.1.1 - ofExp e.2.1) (Sum.elim p fun _ => true) (Sum.elim t 0) a.2 a.1.2 low (Sum.rec pos fun e => (within _ _ e.2.2).1) fun v => by
      obtain ⟨κ, le⟩ := (v.image (·.elim default next)).exists_le
      obtain ⟨x, m, e⟩ := h κ
      choose y k z using fun l => cover l κ (x l.1) (m l.1).1
      refine ⟨Sum.elim (x ·) fun e => y e.1 e.2, Sum.rec (fun j => ⟨Y.sec_anti (Set.empty_subset S) (above_le (sec_mono c) (m j).1), (m j).2⟩)
        fun e => ⟨Y.sec_anti (Set.empty_subset S) (k e.1 e.2), low_side _ (k e.1 e.2)⟩, Option.rec (fun _ => by simp [← e]) fun l i => ?_⟩
      simp [← z l (le _ (Finset.mem_image_of_mem _ i))]
  let y (j) : R.forms S := ⟨⟨x j, Y.mem_germs (m j).2.1⟩, (m j).1⟩
  refine ⟨(y <| .inl ·), fun j => ⟨mem_closure.2 fun κ => ?_, (m (.inl j)).2.2⟩, Subtype.ext (Subtype.ext (by simpa [y] using e none))⟩
  beta_reduce
  rw [show y (.inl j) = ∑ e, y (.inr ⟨(j, κ), e⟩) from Subtype.ext (Subtype.ext (by simpa [y, sub_eq_zero] using e (some (j, κ))))]
  exact sum_mem fun e _ => le_above (within _ _ e.2) (m (.inr ⟨_, e⟩)).2.1

end Rationals

end

end SteinbergForms.Canonical.Model
