import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Fractions
import Gln.GaussianModel.MaassForms.Variety.SlowSequences

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (deg volume)

theorem slow_joint {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {P : Type} (w : ℕ → Weight P) [∀ i, (w i).IsMean] (f : ℕ → ℕ × P → ℝ) (h : ∀ k p, f k p ∈ Set.Icc 0 1) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), Tendsto (fun i => joint 𝒰 w (f (κ i))) 𝒰 (𝓝 (joint 𝒰 w fun p => f (κ p.1) p)) := by
  have t (κ : ℕ → ℕ) : Tendsto (fun i => w i fun y => f (κ i) (i, y)) 𝒰 (𝓝 (joint 𝒰 w fun p => f (κ p.1) p)) :=
    tendsto_ultrafilterLimitMean 𝒰 _ (.of_mem fun i => (w i).mem_Icc fun _ => h ..)
  filter_upwards [slow_tendsto, slow_of_eventually (.of_forall fun k : ℕ => Metric.tendsto_nhds.1 (t fun _ => k) (1 / (k + 1)) (by positivity))] with κ a b
  exact (t κ).congr_dist (squeeze_zero' (by simp) (b.mono fun _ => le_of_lt) (tendsto_one_div_add_atTop_nhds_zero_nat.comp a))

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]

theorem Rand.slow_norm {P : Type} (w : ℕ → Weight P) [∀ i, (w i).IsMean] (a : ℕ → ℕ → P → Bop K) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), Tendsto (fun i => ‖mk 𝒰 w (a (κ i))‖) 𝒰 (𝓝 ‖mk 𝒰 w fun i => a (κ i) i‖) := by
  simpa only [norm_mk] using slow_joint w (fun k p => (a k p.1 p.2).rank) fun _ _ => ⟨Bop.rank_nonneg _, Bop.rank_le_one _⟩

namespace Frac
variable {A C D E F : Filling.Divisor n} {a b c : Frac Y 𝒰} {x y : ℕ → Frac Y 𝒰} {r : ℝ}

def diag (κ : ℕ → ℕ) (x : ℕ → Frac Y 𝒰) : Frac Y 𝒰 :=
  of 𝒰 (fun i => (x (κ i)).exists_denom.choose_spec.choose i) * (of 𝒰 fun i => (x (κ i)).exists_denom.choose i)⁻¹

theorem diag_on (v) {a : ℕ → _} (h : ∀ k, on v (x k) = Rand.mk _ _ (a k)) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), on v (diag κ x) = Rand.mk _ _ fun i => a (κ i) i := by
  obtain ⟨c, f, s, d⟩ : ∃ c f : ℕ → _, (∀ k, IsUnit (of 𝒰 (c k)) ∧ x k * of 𝒰 (c k) = of 𝒰 (f k)) ∧
      ∀ κ, diag κ x = of 𝒰 (fun i => f (κ i) i) * (of 𝒰 fun i => c (κ i) i)⁻¹ := ⟨_, _, fun k => (x k).exists_denom.choose_spec.choose_spec, fun _ => rfl⟩
  have z (k) : Rand.mk 𝒰 (v · |>.mean) ((fun i => (f k i).1) - a k * fun i => (c k i).1) = 0 := by
    rw [map_sub, map_mul, ← h, ← Rand.of_apply, ← Rand.of_apply, ← on_of, ← on_of, ← map_mul, (s k).2, sub_self]
  filter_upwards [Rand.slow_norm (v · |>.mean) fun k i => (c k i).1,
    Rand.slow_norm (v · |>.mean) fun k => (fun i => (f k i).1) - a k * fun i => (c k i).1] with κ p q
  simp only [← Rand.of_apply, ← on_of, norm_on] at p
  simp only [z, norm_zero, tendsto_const_nhds_iff] at q
  have u := isUnit_iff_norm.2 (ge_of_tendsto' p fun _ => isUnit_iff_norm.1 (s _).1)
  refine (u.map (on v)).mul_right_cancel ?_
  rw [← map_mul, d, mul_assoc, inv_mul u, mul_one, on_of, on_of, Rand.of_apply, Rand.of_apply, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact norm_eq_zero.1 q.symm

theorem diag_val {a : ℕ → _} (h : ∀ k, val (x k) = Rand.mk _ _ (a k)) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), val (diag κ x) = Rand.mk _ _ fun i => a (κ i) i := by
  simp only [← on_gauss] at h ⊢; exact diag_on _ h

theorem diag_out (x : ℕ → Frac Y 𝒰) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), val (diag κ x) = Rand.mk _ _ fun i => (val (x (κ i))).out i :=
  diag_val (a := fun k => (val (x k)).out) (by simp)

theorem diag_const (a : Frac Y 𝒰) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun _ => a) = a := (diag_out fun _ => a).mono fun _ e => val_injective (by simpa using e)

theorem diag_congr (h : ∀ᶠ k in atTop, x k = y k) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x = diag κ y := by
  filter_upwards [slow_tendsto, diag_out x, diag_out y] with κ t p q
  rw [← val_injective.eq_iff, p, q, Rand.mk_eq, meanRank, joint_apply, ultrafilterLimitMean_congr (g := fun _ => 0) ((t.eventually h).mono fun i h => by simp [h])]; simp

theorem diag_of (a : ℕ → ℕ → Y.ring) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun k => of 𝒰 (a k)) = of 𝒰 fun i => a (κ i) i :=
  (diag_val (x := fun k => of 𝒰 (a k)) (a := fun k i => (a k i).1) fun _ => rfl).mono fun _ e => val_injective e

variable (x y) in
theorem diag_add : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun k => x k + y k) = diag κ x + diag κ y := by
  filter_upwards [diag_out x, diag_out y, diag_val (x := x + y) (a := fun k => (val (x k)).out + (val (y k)).out) (by simp)] with κ p q r
  exact val_injective (by rw [map_add, p, q, ← map_add]; exact r)

variable (x y) in
theorem diag_mul : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun k => x k * y k) = diag κ x * diag κ y := by
  filter_upwards [diag_out x, diag_out y, diag_val (x := x * y) (a := fun k => (val (x k)).out * (val (y k)).out) (by simp)] with κ p q r
  exact val_injective (by rw [map_mul, p, q, ← map_mul]; exact r)

variable (x y) in
theorem diag_sub : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun k => x k - y k) = diag κ x - diag κ y :=
  (diag_add (fun k => x k - y k) y).mono fun _ e => eq_sub_of_add_eq (by simpa using e.symm)

variable (a x) in
theorem diag_const_mul : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (a * x ·) = a * diag κ x := by
  filter_upwards [diag_mul (fun _ => a) x, diag_const a] with _ p q using by rw [p, q]

variable (x) in
theorem diag_norm : ∀ᶠ κ in slow (𝒰 : Filter ℕ), Tendsto (fun i => ‖x (κ i)‖) 𝒰 (𝓝 ‖diag κ x‖) := by
  filter_upwards [diag_out x, Rand.slow_norm (fun _ => Y.gauss.mean) fun k => (val (x k)).out] with κ e t
  simpa only [norm_def, e, Rand.mk_out] using t

theorem le_norm_diag (h : ∀ k : ℕ, r - 1 / (k + 1 : ℝ) ≤ ‖x k‖) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), r ≤ ‖diag κ x‖ := by
  filter_upwards [slow_tendsto, diag_norm x] with κ p q
  simpa using le_of_tendsto_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.comp p).const_sub r) q fun _ => h _

theorem norm_diag_le (h : ∀ k, ‖x k‖ ≤ r + 1 / (k + 1 : ℝ)) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), ‖diag κ x‖ ≤ r := by
  filter_upwards [slow_tendsto, diag_norm x] with κ p q
  simpa using le_of_tendsto_of_tendsto' q ((tendsto_one_div_add_atTop_nhds_zero_nat.comp p).const_add r) fun _ => h _

variable (Y 𝒰) in
def exact (D : Filling.Divisor n) : AddSubgroup (Frac Y 𝒰) where
  carrier := {x | ∃ a : ℕ → Y.ring, (∀ i, (a i).1 ∈ Y.forms D) ∧ of 𝒰 a = x}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, by simp [h]⟩
  add_mem' := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a + b, fun i => add_mem (h i) (k i), by simp [e, f]⟩

theorem of_mem_exact {a : ℕ → Y.ring} (h : ∀ᶠ i in 𝒰, ∃ b ∈ Y.forms D, b =ᶠ[Y.large] (a i).1) : of 𝒰 a ∈ exact Y 𝒰 D := by
  obtain ⟨b, e⟩ := Eventually.choice (r := fun i (b : Y.forms D) => b.1 =ᶠ[Y.large] (a i).1) (by simpa using h)
  exact ⟨fun i => ⟨_, _, (b i).2⟩, fun i => (b i).2, of_congr e⟩

theorem exact_mono (h : a ∈ exact Y 𝒰 D) (l : D ≤ E) : a ∈ exact Y 𝒰 E := h.imp fun _ h => ⟨fun i => Y.forms_mono l (h.1 i), h.2⟩

theorem const_exact (c) : const Y 𝒰 c ∈ exact Y 𝒰 0 := ⟨_, fun _ => Y.const_mem _, rfl⟩

theorem one_exact : 1 ∈ exact Y 𝒰 0 := by simpa using const_exact (Y := Y) (𝒰 := 𝒰) 1

theorem mul_exact (h : a ∈ exact Y 𝒰 D) (k : b ∈ exact Y 𝒰 E) (e : D + E = F := by module) : a * b ∈ exact Y 𝒰 F := by
  obtain ⟨a, h, rfl⟩ := h
  obtain ⟨b, k, rfl⟩ := k
  exact ⟨a * b, fun i => Y.mul_mem' (h i) (k i) e, map_mul ..⟩

theorem smul_exact (g : Laurent.Sym) : a ∈ exact Y 𝒰 D → g • a ∈ exact Y 𝒰 D := fun ⟨a, h, e⟩ => ⟨g • a, fun i => Y.perm_mem g (h i), e ▸ (smul_of ..).symm⟩

variable (Y 𝒰) in
theorem exists_units {D : ℕ → Filling.Divisor n} (z : ∀ i, Divisor.deg (D i) = 0) : ∃ u : ℕ → Y.ring, (∀ i, (u i).1 ∈ Y.forms (D i)) ∧ IsUnit (of 𝒰 u) := by
  choose a b h _ using fun i => Y.exists_unit (z i) Set.countable_empty
  refine ⟨fun i => ⟨_, _, (h i).left.mem⟩, (h · |>.left.mem), isUnit_iff_norm.2 ?_⟩
  grw [← norm_mul_le_left _ (of 𝒰 fun i => ⟨_, _, (h i).right.mem⟩), ← map_mul, of_congr (b := 1) (.of_forall (h · |>.mul))]; simp

theorem exists_unit_exact (p : 0 ≤ deg D) : ∃ u ∈ exact Y 𝒰 D, IsUnit u :=
  have := Y.gauss.neZero
  have ⟨a, m, u⟩ := exists_units Y 𝒰 (D := fun _ => D - .std n (deg D)) (by simp)
  ⟨_, exact_mono ⟨a, m, rfl⟩ (sub_le_self _ (Divisor.std_nonneg p)), u⟩

theorem diag_exact (h : ∀ᶠ k in atTop, x k ∈ exact Y 𝒰 D) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x ∈ exact Y 𝒰 D := by
  obtain ⟨a, h⟩ := Eventually.choice h
  filter_upwards [slow_tendsto, diag_of a, diag_congr (h.mono fun _ h => h.2)] with κ t e p
  exact p ▸ e ▸ of_mem_exact ((t.eventually h).mono fun i h => ⟨_, h.1 i, .rfl⟩)

theorem exists_exact (h : ∀ ε > 0, ∃ c ∈ exact Y 𝒰 E, ∃ f ∈ exact Y 𝒰 F, r - ε ≤ ‖c‖ ∧ ‖a * c - f‖ ≤ ε) :
    ∃ c ∈ exact Y 𝒰 E, r ≤ ‖c‖ ∧ a * c ∈ exact Y 𝒰 F := by
  choose c hc f hf l z using fun k : ℕ => h (1 / (k + 1)) (by positivity)
  refine (eventually_const (f := slow (𝒰 : Filter ℕ))).1 ?_
  filter_upwards [diag_exact (.of_forall hc), diag_exact (.of_forall hf), le_norm_diag l, norm_diag_le fun k => (z k).trans (zero_add _).ge,
    diag_sub (a * c ·) f, diag_const_mul a c] with κ hc hf l z p q
  rw [p, q, norm_le_zero_iff, sub_eq_zero] at z
  exact ⟨_, hc, l, z ▸ hf⟩

theorem ore_exact (ha : a ∈ exact Y 𝒰 A) (hc : c ∈ exact Y 𝒰 C) (E) : ∃ e ∈ exact Y 𝒰 E, ∃ f ∈ exact Y 𝒰 (A + E - C), a * e = c * f ∧
    volume E * (1 - ‖e‖) ≤ volume (A + E) - volume (A + E - C) * ‖c‖ := by
  obtain ⟨⟨a, h, rfl⟩, c, k, rfl⟩ := And.intro ha hc
  choose e he f hf q r using fun i => Y.exists_ore (h i) (k i) E
  exact ⟨_, ⟨fun i => ⟨_, _, he i⟩, he, rfl⟩, _, ⟨fun i => ⟨_, _, hf i⟩, hf, rfl⟩, by rw [← map_mul, ← map_mul]; exact of_congr (.of_forall q),
    by simpa [norm_of] using (ultrafilterLimitMean 𝒰).mono r⟩

def IsForm (D : Filling.Divisor n) (a : Frac Y 𝒰) : Prop := ∀ E : Filling.Divisor n, E.Ample → ∃ c ∈ exact Y 𝒰 E, IsUnit c ∧ a * c ∈ exact Y 𝒰 (D + E)

theorem IsForm.mul_exact (h : IsForm D a) (k : b ∈ exact Y 𝒰 A) : IsForm (D + A) (a * b) := fun E p => by
  simp only [isUnit_iff_norm]
  refine exists_exact fun ε e => ?_
  obtain ⟨δ, d, l⟩ := (((Divisor.continuous_volume (-E) (A + E)).tendsto 0).eventually_const_lt (sub_lt_self _ (mul_pos e p.volume_pos))).exists_gt
  obtain ⟨c, hc, u, m⟩ := h _ (p.smul d)
  obtain ⟨e, he, f, hf, q, r⟩ := ore_exact k hc E
  rw [zero_smul, zero_add, smul_neg, neg_add_eq_sub] at l
  rw [norm_unit u] at r
  exact ⟨e, he, _, Frac.mul_exact m hf, by nlinarith [p.volume_pos], by simp [mul_assoc, q]; positivity⟩

theorem exists_common {J : Type*} {s : Finset J} {D : J → Filling.Divisor n} {a : J → Frac Y 𝒰} (h : ∀ j ∈ s, IsForm (D j) (a j)) (p : E.Ample) :
    ∃ c ∈ exact Y 𝒰 E, IsUnit c ∧ ∀ j ∈ s, a j * c ∈ exact Y 𝒰 (D j + E) := by
  induction s using Finset.cons_induction generalizing E with
  | empty => simpa using exists_unit_exact p.nonneg
  | cons j s _ ih =>
    simp only [Finset.forall_mem_cons] at h ⊢
    obtain ⟨c, hc, u, m⟩ := ih h.2 (p.smul one_half_pos)
    obtain ⟨d, hd, w, k⟩ := h.1.mul_exact hc _ (p.smul one_half_pos)
    exact ⟨c * d, mul_exact hc hd, u.mul w, by rw [← mul_assoc]; convert k using 2; module, fun j i => mul_assoc (a j) c d ▸ mul_exact (m j i) hd⟩

theorem IsForm.exists_pair (h : IsForm C a) (k : IsForm D b) (p : E.Ample) :
    ∃ c ∈ exact Y 𝒰 E, IsUnit c ∧ a * c ∈ exact Y 𝒰 (C + E) ∧ b * c ∈ exact Y 𝒰 (D + E) := by
  simpa using exists_common (s := .univ) (D := ![C, D]) (a := ![a, b]) (by simp [h, k]) p

theorem isForm_of_exact (h : a ∈ exact Y 𝒰 D) : IsForm D a := fun _ p => (exists_unit_exact p.nonneg).imp fun _ k => ⟨k.1, k.2, mul_exact h k.1⟩

variable (Y 𝒰) in
def S (D : Filling.Divisor n) : Submodule ℤ (Frac Y 𝒰) := AddSubgroup.toIntSubmodule {
  carrier := {a | IsForm D a}
  zero_mem' := isForm_of_exact (zero_mem _)
  neg_mem' h := by simpa [IsForm] using h
  add_mem' h k _ p := (IsForm.exists_pair h k p).imp fun _ h => ⟨h.1, h.2.1, by rw [add_mul]; exact add_mem h.2.2.1 h.2.2.2⟩ }

theorem mem_S : a ∈ S Y 𝒰 D ↔ IsForm D a := .rfl

theorem exact_le (h : a ∈ exact Y 𝒰 D) : a ∈ S Y 𝒰 D := isForm_of_exact h

theorem S_mono (h : a ∈ S Y 𝒰 D) (l : D ≤ E) : a ∈ S Y 𝒰 E := fun F p => (h F p).imp fun _ h => ⟨h.1, h.2.1, exact_mono h.2.2 (by gcongr)⟩

theorem mul_S (h : a ∈ S Y 𝒰 C) (k : b ∈ S Y 𝒰 D) (e : C + D = F := by module) : a * b ∈ S Y 𝒰 F := fun E p => by
  obtain ⟨c, hc, u, m⟩ := k _ (p.smul one_half_pos)
  obtain ⟨d, hd, w, k⟩ := IsForm.mul_exact h m _ (p.smul one_half_pos)
  exact ⟨c * d, mul_exact hc hd, u.mul w, by simp only [mul_assoc] at k ⊢; convert k using 2; rw [← e]; module⟩

theorem smul_S (g : Laurent.Sym) (h : a ∈ S Y 𝒰 D) : g • a ∈ S Y 𝒰 D := fun E p =>
  have ⟨_, hc, u, m⟩ := h E p
  ⟨_, smul_exact g hc, by simpa, by simpa using smul_exact g m⟩

theorem deg_nonneg [n.AtLeastTwo] (h : a ∈ S Y 𝒰 D) (ne : a ≠ 0) : 0 ≤ deg D := fun k => le_of_forall_pos_le_add fun ε p => by
  obtain ⟨c, -, u, f, m, e⟩ := h (.std n fun _ => ε) (by simpa [Divisor.Ample])
  by_contra l
  rw [of_congr (b := 0) (.of_forall fun i => Y.gauss.eq_zero_of_deg (m i) fun h => l (by simpa using h k)), map_zero] at e
  exact ne (u.mul_left_eq_zero.1 e.symm)

theorem mem_of_near (h : ∀ ε > 0, ∃ C, (∀ k, deg C k ≤ ε) ∧ ∃ c ∈ S Y 𝒰 C, ∃ f ∈ S Y 𝒰 (D + C), 1 - ε ≤ ‖c‖ ∧ ‖a * c - f‖ ≤ ε) : a ∈ S Y 𝒰 D := fun E p => by
  simp only [isUnit_iff_norm]
  refine exists_exact fun ε e => ?_
  obtain ⟨δ, d, l, w⟩ := ((eventually_le_nhds e).and (eventually_all.2 fun k => eventually_lt_nhds (p k))).exists_gt
  obtain ⟨C, dC, c, hc, f, hf, r, z⟩ := h δ d
  obtain ⟨b, -, u, hc, hf⟩ := IsForm.exists_pair hc hf (E := E - C) fun k => by simpa using (dC k).trans_lt (w k)
  exact ⟨c * b, by simpa using hc, f * b, by simpa using hf, by rw [norm_mul_unit _ u]; linarith, by rw [← mul_assoc, ← sub_mul, norm_mul_unit _ u]; linarith⟩

theorem diag_S (p : E.Ample) (l : 0 ≤ E) (h : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, x k ∈ S Y 𝒰 (D + ε • E)) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x ∈ S Y 𝒰 D := by
  have {ε : ℝ} (e : 0 < ε) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), ∃ c ∈ exact Y 𝒰 (ε • E), 1 ≤ ‖c‖ ∧ diag κ x * c ∈ exact Y 𝒰 (D + ε • E) := by
    obtain ⟨c, h⟩ := ((h _ (half_pos e)).mono fun _ h => h _ (p.smul (half_pos e))).choice
    filter_upwards [diag_exact (h.mono fun _ h => h.1), diag_exact (h.mono fun _ h => h.2.2), diag_mul x c, diag_norm c, slow_tendsto] with κ a b e r t
    exact ⟨_, exact_mono a (smul_le_smul_of_nonneg_right (by linarith) l), ge_of_tendsto r ((t.eventually h).mono fun _ h => isUnit_iff_norm.1 h.2.1),
      by rw [← e]; convert b using 2; module⟩
  filter_upwards [eventually_countable_forall.2 fun m : ℕ => this (ε := 1 / (m + 1)) (by positivity)] with κ h
  refine mem_of_near fun ε e => ?_
  obtain ⟨m, w⟩ := (eventually_all.2 fun k => (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Divisor.deg E k)).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨c, hc, r, f⟩ := h m
  exact ⟨_, by simpa using w, c, exact_le hc, _, exact_le f, by linarith, by simp [e.le]⟩

theorem saturated (p : E.Ample) (l : 0 ≤ E) {J : Type*} [Countable J] {f : J → Frac Y 𝒰} {D : J → Filling.Divisor n}
    (h : ∀ s : Finset J, ∀ ε > 0, ∃ x, 1 - ε ≤ ‖x‖ ∧ ∀ j ∈ s, f j * x ∈ S Y 𝒰 (D j + ε • E)) : ∃ x, IsUnit x ∧ ∀ j, f j * x ∈ S Y 𝒰 (D j) := by
  obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  choose x r m using fun k : ℕ => h (s k) (1 / (k + 1)) (by positivity)
  have (j : J) := diag_S (x := (f j * x ·)) (D := D j) p l fun ε e => by
    filter_upwards [t.eventually_ge_atTop {j}, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e] with k a b
    exact S_mono (m k j (by simpa using a)) (add_le_add_right (smul_le_smul_of_nonneg_right b l) _)
  obtain ⟨κ, r, h⟩ := ((le_norm_diag r).and (eventually_countable_forall.2 fun j => (this j).and (diag_const_mul (f j) x))).exists
  exact ⟨_, isUnit_iff_norm.2 r, fun j => (h j).2 ▸ (h j).1⟩

end Frac
end SteinbergForms.Cover
