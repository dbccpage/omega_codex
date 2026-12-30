import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent
import Gln.GaussianModel.RankTwo.Lattices.Spectral.HyperbolaUnfolding

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Function MeasureTheory Set NumberField
open scoped MatrixGroups
variable {H : Subgroup G} {Δ M M₀ c k m : FldInt} {s t : Arch} {S : Set G} {R : ℝ} {φ : G → ℝ} {r w : G}

structure Period (H : Subgroup G) (M : FldInt) : Prop where
  ne : M ≠ 0
  mem : M ∈ datum.N
  ge (δ : SL(2, FldInt)) : (∀ i j, M ∣ (δ.1 - 1) i j) → ofSL δ ∈ H
  le : H ≤ Γ

theorem Period.mul (P : Period H M) (n : c ≠ 0) : Period H (M * c) :=
  ⟨mul_ne_zero P.ne n, Ideal.mul_mem_right _ _ P.mem, fun δ h => P.ge δ fun i j => dvd_of_mul_right_dvd (h i j), P.le⟩
theorem Period.lower_mem (P : Period H M) (a : FldInt) : lower (toAdele M * a) ∈ H := by simpa using P.ge (lower (M * a)) (by simp)
theorem Period.upper_mem (P : Period H M) (a : FldInt) : upper (toAdele M * a) ∈ H := by simpa using P.ge (upper (M * a)) (by simp)

def lowerUnipotentAtInfinity (M : FldInt) (x : Arch) : G := lower (Adele.inf (toArch M * x))
theorem lowerUnipotentAtInfinity_add (M x y) : lowerUnipotentAtInfinity M (x + y) = lowerUnipotentAtInfinity M x * lowerUnipotentAtInfinity M y := by simp only [lowerUnipotentAtInfinity, mul_add, map_add, lower_add]
@[simp] theorem lowerUnipotentAtInfinity_zero : lowerUnipotentAtInfinity M 0 = 1 := by simp only [lowerUnipotentAtInfinity, mul_zero, map_zero, lower_zero]
@[simp] theorem bigCellMatrix_inv (x) : (lowerUnipotentAtInfinity M x)⁻¹ = lowerUnipotentAtInfinity M (-x) := inv_eq_of_mul_eq_one_right (by simp [← lowerUnipotentAtInfinity_add])
@[fun_prop] theorem continuous_bigCellMatrix (M) : Continuous (lowerUnipotentAtInfinity M) := by unfold lowerUnipotentAtInfinity; fun_prop
def glide (M : FldInt) (g : G) (z : Arch × Arch) : G := lowerUnipotentAtInfinity M z.1 * g * lowerUnipotentAtInfinity M z.2
theorem continuous_glide (M g) : Continuous (glide M g) := ((continuous_bigCellMatrix M).fst'.mul_const g).mul (continuous_bigCellMatrix M).snd'

def markNorm (g : G) : ℝ := ∏ v, markAt (mark g) v ^ v.mult
theorem markAt_pos (g : G) (v) : 0 < markAt (mark g) v := (unimodular_iff.1 (mark_ne_zero g)).1 v
theorem markNorm_pos (g) : 0 < markNorm g := Finset.prod_pos fun v _ => pow_pos (markAt_pos g v) _
@[fun_prop] theorem continuous_markNorm : Continuous markNorm := by unfold markNorm; fun_prop
theorem toArch_ne (n : c ≠ 0) (v) : toArch c v ≠ 0 := (map_ne_zero v.embedding).2 (by simpa)

def discVol (R : ℝ) : ℝ := volume.real (Metric.closedBall (0 : Arch) R)
theorem archNorm_pos (n : ∀ v, t v ≠ 0) : 0 < archNorm t := Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.2 (n v)) _

theorem volume_disc (n : ∀ v, t v ≠ 0) (b : Arch) : volume {x : Arch | ∀ v, ‖(t * x + b) v‖ ≤ R} = .ofReal (discVol R / archNorm t) := by
  have d : |(Algebra.lmul ℝ Arch t).det| = _ := abs_norm_eq t
  trans volume (Algebra.lmul ℝ Arch t ⁻¹' Metric.closedBall (-b) R)
  · congr 1; ext x; simp [dist_eq_norm, ArchOf.norm_le_iff]
  rw [Measure.addHaar_preimage_linearMap _ (abs_pos.1 (d ▸ archNorm_pos n)), abs_inv, d, Measure.addHaar_closedBall_center, div_eq_inv_mul, discVol,
    ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal measure_closedBall_lt_top.ne]

theorem measurableSet_disc {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → Arch} (c : Continuous f) :
    MeasurableSet {x | ∀ v, ‖f x v‖ ≤ R} := by rw [ofPred_forall]; exact .iInter fun v => (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem volume_glide (z : M ≠ 0) (n : ∀ v, t v ≠ 0) (e : (w 0 1).1 = t) (b : ∀ g, φ g ≠ 0 → ‖(mark g, auxMu * angle g)‖ ≤ R) :
    volume (support fun z => φ (r * glide M w z)) ≤ .ofReal (discVol R / intNorm M * (discVol R / (archNorm t * intNorm M * markNorm r))) := by
  choose i l using fun v => show ∃ i, markAt (mark r) v = ‖(r i 1).1 v‖ from Fin.exists_fin_two.2 (max_choice ..)
  let y (g : G) : Arch := .of (fun v => (g (i v) 1).1 v) fun _ => ArchOf.im_eq_zero _
  have x := volume_disc (R := R) (t := t * toArch M * y r) (fun v => mul_ne_zero (mul_ne_zero (n v) (toArch_ne z v)) (norm_pos_iff.1 ((markAt_pos r v).trans_eq (l v)))) (y (r * w))
  rw [map_mul archNorm, map_mul archNorm, archNorm_int, show archNorm (y r) = markNorm r by simp [archNorm_apply, markNorm, l, y]] at x
  rw [ENNReal.ofReal_mul (by unfold discVol; positivity), ← x, ← lintegral_indicator_const (measurableSet_disc (by fun_prop))]
  obtain ⟨f, _, k⟩ : ∃ f : Arch → Adele, Continuous f ∧ ∀ x, auxMu * angle (r * lowerUnipotentAtInfinity M x * w) = f x :=
    ⟨_, (continuous_angle.comp' (((continuous_bigCellMatrix M).const_mul r).mul_const w)).const_mul (toAdele auxMu), fun _ => rfl⟩
  refine (measure_mono (t := {z | (∀ v, ‖(t * toArch M * y r * z.1 + y (r * w)) v‖ ≤ R) ∧
    ∀ v, ‖(toArch M * z.2 + (f z.1).1) v‖ ≤ R}) fun z h => ?_).trans ((Measure.prod_apply_le ?_).trans (lintegral_mono fun x => ?_))
  · obtain ⟨x, u⟩ := norm_prod_le_iff.1 (b _ h)
    simp only [glide, ← mul_assoc, lowerUnipotentAtInfinity.eq_1 M z.2, lower_eq_slide, angle_mul_slide, mark_mul_slide, mul_add, k, Leg.val_mu ▸ Leg.mu.val_mul_inv] at x u
    refine ⟨fun v => le_trans (congrArg _ ?_).le ((le_markAt _ (i v) v).trans ((markAt_le ..).trans x)), fun v => le_trans (by simp [add_comm]) ((Adele.norm_apply_le _ v).trans u)⟩
    simp only [y, mark, mul_entry]; simp [lowerUnipotentAtInfinity, e]; ring
  · rw [ofPred_and]; refine .inter (measurableSet_disc ?_) (measurableSet_disc ?_) <;> fun_prop
  · refine le_indicator_apply (fun _ => ?_) fun h => (measure_mono_null (t := ∅) (fun _ k => h k.1) measure_empty).le
    rw [← archNorm_int, ← volume_disc (toArch_ne z) (f x).1]
    exact measure_mono (by simp only [preimage_ofPred_eq, ofPred_subset_ofPred, and_imp, imp_self, implies_true])

theorem exists_corner (z : M ≠ 0) (n : c ≠ 0) (o : ∀ v, s v ≠ 0) (κ) : ∃ w : G, (w 0 1).1 = s * toArch c ∧ ∀ (g : G) (A : Fin 2 → Fin 2 → FldInt),
    (∀ i j, (g i j).1 = s * toArch (A i j)) → A 0 1 = c → atLevel g = κ → ∀ x, glide M g x = glide M w (x + toPair (A 1 1 / ↑(c * M), A 0 0 / ↑(c * M))) := by
  obtain ⟨w, f⟩ : ∃ w : SL(2, Arch), w.1 = !![0, s * toArch c; -(s * toArch c)⁻¹, 0] := ⟨⟨_, by ext v; have := toArch_ne n v; have := o v; simp; field_simp⟩, rfl⟩
  refine ⟨ofParts w κ, congrFun₂ f 0 1, ?_⟩
  rintro g A k rfl e x
  have a v x : atPlace v (lowerUnipotentAtInfinity M x) = lower (v.embedding M * x v) := by entries [lowerUnipotentAtInfinity, toArch_apply]
  have b x : atLevel (lowerUnipotentAtInfinity M x) = 1 := by entries [lowerUnipotentAtInfinity]
  refine ext_parts (fun v => ?_) (by simp [glide, b, e])
  have d := det_eq (atPlace v g)
  have n : v.embedding (algebraMap _ _ (A 0 1)) ≠ 0 := toArch_ne n v
  have z : v.embedding (algebraMap _ _ M) ≠ 0 := toArch_ne z v
  specialize o v
  simp [k, toArch_apply, RingOfIntegers.val] at d
  simp only [glide, map_mul (atPlace v), a]
  apply ext_entries <;> simp only [mul_entry] <;> simp [f, k, toArch_apply, RingOfIntegers.val] <;> clear a b f k <;> grind only

def term (M : FldInt) (φ : G → ℝ) (m k : FldInt) (r γ : G) : ℂ := ∫ z in dom ×ˢ dom, φ (r * glide M γ z) * waves m k z

theorem exists_bound (s : HasCompactSupport φ) : ∃ R > 0, ∀ g, φ g ≠ 0 → ‖(mark g, auxMu * angle g)‖ ≤ R :=
  (s.image (continuous_mark.prodMk (continuous_angle.const_mul (toAdele auxMu)))).isBounded.exists_pos_norm_le.imp
    fun _ h => ⟨h.1, fun g n => h.2 _ ⟨g, subset_tsupport _ n, rfl⟩⟩

structure Block (Δ M : FldInt) (S : Set G) (s : Arch) (A : G → Matrix (Fin 2) (Fin 2) FldInt) : Prop where
  sq : s * s * toArch Δ = 1
  entry : ∀ g ∈ S, ∀ i j, (g i j).1 = s * toArch (A g i j)
  level : ∃ κ, ∀ g ∈ S, atLevel g = κ
  mul : ∀ g ∈ S, ∀ δ : SL(2, FldInt), (∀ i j, M ∣ (δ.1 - 1) i j) → g * ofSL δ ∈ S

def Saves (M : FldInt) (S : Set G) : Prop := ∀ φ k, Continuous φ → HasCompactSupport φ → k ≠ 0 → ∃ C R, ∀ r m, R < markNorm r →
  (S ∩ support (term M φ m k r)).Finite → ‖∑' γ : S, term M φ m k r γ‖ ≤ C * markNorm r ^ (-1 / 20 : ℝ)

theorem tsum_fibres {ι : Type} {f : G → ℂ} (h : (S ∩ support f).Finite) (a : G → ι) (t : Finset ι) (m : ∀ g ∈ S, f g ≠ 0 → a g ∈ t) :
    ∑' g : S, f g = ∑ i ∈ t, ∑' g : {g ∈ S | a g = i}, f g := by
  classical
  simp only [tsum_subtype _ f]
  rw [← Summable.tsum_finsetSum fun i _ => summable_of_hasFiniteSupport (h.subset (by rw [support_indicator]; gcongr; simp))]
  exact tsum_congr fun g => by have := m g; by_cases i : g ∈ S <;> simp [indicator, i]; grind

namespace Block
variable {A : G → Matrix (Fin 2) (Fin 2) FldInt} (P : Block Δ M₀ S s A) {g h : G}
include P

theorem ne : Δ ≠ 0 := by rintro rfl; simpa using P.sq
theorem apply_ne (v) : s v ≠ 0 := fun e => by simpa [e] using congr($(P.sq) v)
theorem cancel {a b : FldInt} (e : s * toArch a = s * toArch b) : a = b :=
  RingOfIntegers.ext (toArch.injective (by linear_combination s * toArch Δ * e + (toArch b - toArch a) * P.sq))
theorem det (m : g ∈ S) : A g 0 0 * A g 1 1 - A g 0 1 * A g 1 0 = Δ := by
  have d := det_eq (atArch g); have := P.sq
  simp only [atArch_apply, P.entry g m] at d
  apply P.cancel; simp only [map_sub, map_mul]; grind only
theorem inj (m : g ∈ S) (n : h ∈ S) (e : ∀ i j, A g i j = A h i j) : g = h :=
  ext_parts (fun v => by ext i j; simp [P.entry, m, n, e]) (P.level.elim fun _ k => (k g m).trans (k h n).symm)
theorem fill (m : g ∈ S) {B : Matrix _ _ _} (d : B.det = Δ) (e : ∀ i j, Δ * M₀ ∣ B i j - A g i j) : ∃ h ∈ S, A h = B := by
  choose T e using e
  have a := (Matrix.det_fin_two _).trans (P.det m)
  have k : A g * (1 + M₀ • ((A g).adjugate * .of T)) = B := by
    rw [mul_add, mul_smul_comm, ← mul_assoc, Matrix.mul_adjugate, a]; refine Matrix.ext fun i j => ?_; simp; linear_combination -e i j
  obtain ⟨δ, f⟩ : ∃ δ : SL(2, FldInt), δ.1 = 1 + M₀ • ((A g).adjugate * .of T) := ⟨⟨_, by simpa [a, d, P.ne] using congrArg Matrix.det k⟩, rfl⟩
  have n := P.mul g m δ fun i j => by simp [f]
  refine ⟨_, n, Matrix.ext fun i j => P.cancel ?_⟩
  rw [← P.entry _ n, ← k, ← f, mul_entry]; simp [Matrix.mul_apply, P.entry g m]; ring

theorem corner_le (z : M ≠ 0) (i : M ∈ datum.N) (d : Δ * M₀ ∣ M) (h : Continuous φ) (p : HasCompactSupport φ) (n : k ≠ 0) : ∃ C ≥ 0, ∀ c ≠ 0, ∀ r m,
    ‖∑' g : {g ∈ S | A g 0 1 = c}, term M φ m k r g‖ ≤ C / markNorm r * intNorm c ^ (-1 / 20 : ℝ) := by
  obtain ⟨C, _, l⟩ := sum_hyper_le P.ne z i n
  obtain ⟨R, -, u⟩ := exists_bound p
  obtain ⟨B, b⟩ := p.exists_bound_of_continuous h
  obtain ⟨κ, K⟩ := P.level
  have := (norm_nonneg _).trans (b 1); have := archNorm_pos P.apply_ne
  refine ⟨C * B * (discVol R / intNorm M) ^ 2 / archNorm s, by positivity, fun c o r m => ?_⟩
  obtain ⟨w, e, f⟩ := exists_corner z o P.apply_ne κ
  have v := volume_glide (r := r) z (fun v => mul_ne_zero (P.apply_ne v) (toArch_ne o v)) e u
  have t := v.trans_lt ENNReal.ofReal_lt_top
  have T : Hyper Δ M c ((fun g => (A g 1 1, A g 0 0)) '' {g ∈ S | A g 0 1 = c}) := ⟨forall_mem_image.2 fun g a => ⟨A g 1 0, by linear_combination P.det a.1 + A g 1 0 * a.2⟩, by
    rintro _ ⟨g, ⟨a, rfl⟩, rfl⟩ y x x' ⟨t, e⟩
    obtain ⟨h, m, f⟩ := P.fill a (B := !![y.2, A g 0 1; A g 1 0 + M * t, y.1]) (by rw [Matrix.det_fin_two_of]; linear_combination e + P.det a)
      (by simpa using ⟨d.trans x', d.mul_right _, d.trans x⟩)
    exact ⟨h, by simp [m, f]⟩⟩
  replace l := l c o _ T m (fun z => φ (r * glide M w z))
    (.ofReal ((integrableOn_iff_integrable_of_support_subset subset_rfl).1 (.of_bound t (h.comp' ((continuous_glide M w).const_mul r)).aestronglyMeasurable B (.of_forall fun _ => b _))))
  rw [tsum_image (fun n : FldInt × FldInt => ∫ z in dom ×ˢ dom, φ (r * glide M w (z + toPair (n.1 / ↑(c * M), n.2 / ↑(c * M)))) * waves m k z) fun γ x δ y e => by
    obtain ⟨d, a⟩ := Prod.mk.inj e
    exact P.inj x.1 y.1 (by simpa [a, d, x.2, y.2, o] using (P.det x.1).trans (P.det y.1).symm)] at l
  refine ((congrArg norm (tsum_congr fun γ => by simp only [term, f _ _ (P.entry _ γ.2.1) γ.2.2 (K _ γ.2.1)])).trans_le l).trans ?_
  have := markNorm_pos r
  have z : (intNorm c : ℝ) ≠ 0 := by simpa
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := support fun z => φ (r * glide M w z)) (by simp)]
  grw [(Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (C := B) t fun _ _ => by simpa using b _), Measure.real,
    ENNReal.toReal_le_of_le_ofReal (by have := archNorm_nonneg (s * toArch c); unfold discVol; positivity) v]
  apply le_of_eq; simp only [map_mul, archNorm_int]; field_simp

theorem saves (z : M ≠ 0) (i : M ∈ datum.N) (d : Δ * M₀ ∣ M) : Saves M S := fun φ k h p n => by
  classical
  obtain ⟨C, _, a⟩ := P.corner_le z i d h p n
  obtain ⟨D, _, b⟩ := sum_box_le
  obtain ⟨R, _, u⟩ := exists_bound p
  obtain ⟨L, -, w⟩ := (p.image continuous_markNorm).isBounded.exists_pos_norm_le
  let B := ∏ v : InfinitePlace Fld, (2 * R / ‖s v‖) ^ v.mult
  refine ⟨C * D * B * B ^ (-1 / 20 : ℝ), L / archNorm s, fun r m low f => ?_⟩
  have := markNorm_pos r
  have z : ∀ c ∈ f.toFinset.image (A · 0 1), c ≠ 0 ∧ ∀ v, ‖toArch (c : FldInt) v‖ ^ v.mult ≤ (2 * R / ‖s v‖) ^ v.mult * markAt (mark r) v ^ v.mult := by
    refine Finset.forall_mem_image.2 fun g i => ?_
    obtain ⟨i, n⟩ := f.mem_toFinset.1 i
    obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero n
    replace n := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul n)
    refine ⟨fun o => ?_, fun v => ?_⟩
    · have d : 1 ≤ (intNorm (A g 1 1) : ℝ) := Nat.one_le_cast_iff_ne_zero.2 fun e => P.ne (by simp [← P.det i, o, intNorm_eq_zero.1 e])
      have x j : ((r * glide M g z) j 1).1 = s * toArch (A g 1 1) * (r j 1).1 := by simp only [glide, mul_entry]; simp [lowerUnipotentAtInfinity, P.entry g i, o, mul_comm]
      have e : markNorm (r * glide M g z) = archNorm s * intNorm (A g 1 1) * markNorm r := by
        simp only [← archNorm_int, ← map_mul]
        simp only [markNorm, archNorm_apply, ← Finset.prod_mul_distrib, ← mul_pow, markAt, mark, x, ArchOf.mul_apply _ (Prod.fst _), norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
      have y := archNorm_pos P.apply_ne
      have l := le_of_abs_le (w _ ⟨_, subset_tsupport _ n, rfl⟩)
      grw [e, ← d] at l; linarith [(div_lt_iff₀ y).1 low]
    have x : (glide M g z 0 1).1 = s * toArch (A g 0 1) := by simp only [glide, mul_entry]; simp [lowerUnipotentAtInfinity, P.entry g i]
    have k i j : ‖(r i 1).1 v * ((r * glide M g z) j 1).1 v‖ ≤ markAt (mark r) v * R :=
      norm_mul_le_of_le (le_markAt (mark r) i v) ((le_markAt _ j v).trans ((markAt_le ..).trans (norm_prod_le_iff.1 (u _ n)).1))
    rw [← inv_mul_cancel_left r (glide ..), mul_entry, inv_entries] at x
    rw [← mul_pow]; gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 (P.apply_ne v)), ← norm_mul, ← ArchOf.mul_apply, ← x]
    exact le_trans (by simp [sub_eq_add_neg]) ((norm_sub_le_of_le (k 1 0) (k 0 1)).trans_eq (by ring))
  rw [tsum_fibres f (A · 0 1) _ fun g i n => Finset.mem_image_of_mem (A · 0 1) (f.mem_toFinset.2 ⟨i, n⟩)]
  refine (norm_sum_le_of_le _ fun c i => a c (z c i).1 r m).trans ?_
  grw [← Finset.mul_sum, b _ (fun v => by have := markAt_pos r v; have := P.apply_ne v; positivity) _ z, Finset.prod_mul_distrib, ← markNorm, Real.mul_rpow (by positivity) this.le]
  apply le_of_eq; simp only [B]; field_simp

end Block

theorem Saves.of_fibres {ι : Type} [Finite ι] (a : G → ι) (h : ∀ i, Saves M {g ∈ S | a g = i}) : Saves M S := fun φ k c p n => by
  have := Fintype.ofFinite ι
  choose C R b using fun i => h i φ k c p n
  obtain ⟨L, l⟩ := Finite.exists_le R
  refine ⟨∑ i, C i, L, fun r m low f => ?_⟩
  rw [tsum_fibres f a .univ (by simp), Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => b i r m ((l i).trans_lt low) (f.subset fun _ m => ⟨m.1.1, m.2⟩)

theorem Period.saves (P : Period H M₀) {σ : G} (q : Fin 2 → Fin 2 → Fld) (e : ∀ i j, (σ i j).1 = toArch (q i j)) :
    ∃ D ≠ 0, ∀ M ≠ 0, D ∣ M → Saves M {g | σ⁻¹ * g ∈ H} := by
  classical
  have := Fintype.ofFinite ModN
  obtain ⟨⟨D, n⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors FldInt) (uncurry q)
  choose B h using h
  have z := nonZeroDivisors.ne_zero n
  replace h i j : q i j = (D : Fld)⁻¹ * B (i, j) := by simp [RingOfIntegers.val, h, Algebra.smul_def, z]
  refine ⟨D * D * auxMu * (M₀ * auxMu), by simp [z, P.ne], fun M o d => .of_fibres (fun g => (σ⁻¹ * g ∈ Γ₀.map ofSL, atLevel g)) fun (Q, κ) => ?_⟩
  let l : Leg := if Q then 1 else .mu
  have (g) (m : g ∈ {g ∈ {g | σ⁻¹ * g ∈ H} | (σ⁻¹ * g ∈ Γ₀.map ofSL, atLevel g) = (Q, κ)}) :
      ∃ A : Matrix _ _ FldInt, ∀ i j, (g i j).1 = toArch (D : Fld)⁻¹ * l⁻¹.root.1 * toArch (A i j) := by
    obtain ⟨γ, k⟩ := range_ofInt.ge (P.le m.1)
    have x : γ.leg = l := if_congr (by rw [← (Prod.mk.inj m.2).1, ← k]; rfl) rfl rfl
    refine ⟨.of fun i j => B (i, 0) * γ 0 j + B (i, 1) * γ 1 j, fun i j => ?_⟩
    rw [← mul_inv_cancel_left σ g, ← k, mul_entry]; simp [ofInt_apply, x, e, h]; ring
  choose! A a using this
  refine Block.saves (Δ := D * D * if Q then 1 else auxMu) (M₀ := M₀ * auxMu) ⟨?_, a, ⟨κ, fun g m => (Prod.mk.inj m.2).2⟩, fun g m δ k => ?_⟩ o
    (Ideal.mem_of_dvd _ (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd d)) P.mem) (.trans (by gcongr; split_ifs <;> simp) d)
  · have x : l⁻¹.root * l⁻¹.root * toAdele (if Q then 1 else auxMu) = 1 := by by_cases k : Q <;> simp [l, k, ← Leg.val_mu]
    have y : toArch (D : Fld)⁻¹ * toArch D = 1 := by simp [← map_mul, z]
    replace x : l⁻¹.root.1 * l⁻¹.root.1 * toArch ↑(if Q then 1 else auxMu : FldInt) = 1 := congrArg Prod.fst x
    simp only [map_mul, RingOfIntegers.val] at x y ⊢
    generalize (if Q then 1 else auxMu) = u at x; clear * - x y; grind only
  have x : ofSL δ ∈ Γ₀.map ofSL := ⟨δ, by simpa [mem_Γ₀] using dvd_of_mul_left_dvd (k 1 0), rfl⟩
  have y : atLevel (ofSL δ) = 1 := Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    simpa [sub_eq_zero, Matrix.one_apply] using toModN_eq_zero.2 (Ideal.mem_of_dvd _ (dvd_of_mul_right_dvd (k i j)) P.mem)
  simpa only [mem_ofPred_eq, ← mul_assoc, mul_mem_cancel_right x, mul_mem_cancel_right ((P.mul auxMu_ne_zero).ge δ k), map_mul, y, mul_one] using m

end RankTwoForms.Lattices.Spectral
