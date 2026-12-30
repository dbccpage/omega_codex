import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.BerkovichTopology

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n : ℕ} {U V : Set (Pt n)} {g : Pt n → Cl} {φ σ G : Pt n → ℝ} {E D ε : ℝ}

theorem le_rpow_iff {a : Cl} {t : ℝ} : ‖a‖ ≤ (ℓ : ℝ) ^ t ↔ ‖a‖₊ ≤ pw (-t) := by rw [← NNReal.coe_le_coe, coe_power₂, neg_neg]; rfl
theorem rpow_le_iff {a : Cl} {t : ℝ} : (ℓ : ℝ) ^ t ≤ ‖a‖ ↔ pw (-t) ≤ ‖a‖₊ := by rw [← NNReal.coe_le_coe, coe_power₂, neg_neg]; rfl

namespace Harmonic

theorem const (c : ℝ) : Harmonic V fun _ => c := ⟨1, fun k => ⟨_, analytic_const (scalar (-⌊k * c⌋)), fun _ _ => ⟨scalar_ne _, by
  simpa [abs_sub_comm, Int.abs_fract] using (Int.fract_lt_one (k * c)).le⟩⟩⟩

theorem add : Harmonic V φ → Harmonic V G → Harmonic V fun z => φ z + G z := fun ⟨C, h⟩ ⟨D, l⟩ => ⟨C + D, fun k => by
  obtain ⟨⟨f, a, h⟩, g, b, l⟩ := And.intro (h k) (l k)
  refine ⟨_, analytic_mul₂ a b, fun z m => ⟨mul_ne_zero (h z m).1 (l z m).1, ?_⟩⟩
  grw [nnnorm_mul, log_mul₂ (by simp [h z m]) (by simp [l z m]), mul_add, add_sub_add_comm, abs_add_le, (h z m).2, (l z m).2]⟩

theorem const_mul (h : Harmonic V G) (c : ℝ) : Harmonic V (c * G ·) := h.imp fun _ h k => by simpa only [mul_assoc] using h (k * c)
theorem sub (h : Harmonic V φ) (k : Harmonic V G) : Harmonic V fun z => φ z - G z := by simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))
theorem subset (h : Harmonic V G) (l : U ⊆ V) : Harmonic U G := h.imp fun _ h k => (h k).imp fun _ h => ⟨analytic_mono₂ h.1 l, fun z m => h.2 z (l m)⟩
theorem congr (h : Harmonic V G) (e : ∀ z ∈ V, G z = φ z) : Harmonic V φ := h.imp fun _ h k => (h k).imp fun _ h => ⟨h.1, fun z m => e z m ▸ h.2 z m⟩

theorem span {S : Set (Pt n → ℝ)} (m : G ∈ Submodule.span ℝ S) (h : ∀ G ∈ S, Harmonic V G) : Harmonic V G :=
  Submodule.span_induction (p := fun G _ => Harmonic V G) h (const 0) (fun _ _ _ _ => add) (fun c _ _ h => h.const_mul c) m

theorem of_analytic (h : Analytic V g) (o : Above V (‖g ·‖₊)) : Harmonic V fun z => lg ‖g z‖₊ := by
  obtain ⟨⟨C, u⟩, c, p, l⟩ := And.intro (exists_nnnorm_le_of_analytic h) o
  refine ⟨max |lg c| |lg C|, fun k => ⟨(g · ^ ⌊k⌋), ?_, fun z m => ⟨zpow_ne_zero _ (nnnorm_pos.1 (o.pos m)), ?_⟩⟩⟩
  · obtain ⟨j, e | e⟩ := ⌊k⌋.eq_nat_or_neg
    exacts [by simpa [e] using analytic_pow h j, by simpa [e] using analytic_pow (analytic_inv₂ h o) j]
  have : lg ‖g z ^ ⌊k⌋‖₊ = ⌊k⌋ * lg ‖g z‖₊ := by simp [lg, Real.logb, mul_div_assoc]
  grw [this, ← sub_mul, abs_mul, abs_sub_comm, Int.self_sub_floor, Int.abs_fract, Int.fract_lt_one, one_mul]
  exact abs_le_max_abs_abs (log_le_log₂ p (l z m)) (log_le_log₂ (o.pos m) (u z m))

theorem of_leading {f} : Leading V f → Above V (‖f ·‖₊) → Harmonic V fun z => lg ‖f z‖₊ := fun ⟨q, l, h⟩ ⟨c, p, k⟩ => by
  obtain ⟨ε, o, u⟩ := exists_between p
  obtain ⟨g, a, h⟩ := h ε o
  have e (z) (m : z ∈ V) : ‖g z‖₊ = ‖f z‖₊ := by have := max_eq_of_near l (h z m); grind [nnnorm_toC]
  exact (of_analytic a ⟨c, p, fun z m => (k z m).trans (e z m).ge⟩).congr fun z m => by rw [e z m]

theorem bdd (h : Harmonic V G) : ∃ C, ∀ z ∈ V, G z ≤ C := by
  obtain ⟨C, h⟩ := h
  obtain ⟨g, a, h⟩ := h 1
  obtain ⟨D, l⟩ := exists_nnnorm_le_of_analytic a
  exact ⟨lg D + C, fun z m => by linarith [abs_le.1 (h z m).2, log_le_log₂ (nnnorm_pos.2 (h z m).1) (l z m)]⟩

theorem dist [NeZero n] (h : Bounded V) {y} (p : Above V (‖·.base - y‖₊)) : Harmonic V fun z => lg ‖z.base - y‖₊ := by
  have := of_leading (h.leading_tilt y)
  simp only [nnnorm_untilt, Curve.nnnorm_tilt_sub] at this; exact this p

theorem eventually (h : Harmonic V G) (p : 0 < ε) : ∀ᶠ k : ℝ in atTop, ∃ g, Analytic V g ∧ ∀ z ∈ V, pw (-((G z - ε) * k)) ≤ ‖g z‖₊ ∧ ‖g z‖₊ ≤ pw (-((G z + ε) * k)) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [(tendsto_id.const_mul_atTop p).eventually_ge_atTop C] with k (l : C ≤ ε * k)
  refine (h k).imp fun g => .imp_right fun h z m => ?_
  have o := nnnorm_ne_zero_iff.2 (h z m).1
  rw [← le_log_iff o, ← log_le_iff_le_powNeg o]; constructor <;> linarith [abs_le.1 (h z m).2]

end Harmonic

variable [NeZero n]

def Rough (V : Set (Pt n)) (σ : Pt n → ℝ) (E : ℝ) : Prop := ∀ x ∈ V, ∀ (ι : Type) [Finite ι] (U : ι → Set (Pt n)) (c : ι → ℝ),
  (∀ i, Affinoid (U i) ∧ U i ⊆ V ∧ ∀ z ∈ U i, σ z ≤ c i) →
    ∃ f, Analytic V f ∧ ∃ k > (0 : ℝ), pw (-((σ x - E) * k)) ≤ ‖f x‖₊ ∧ ∀ i, ∀ z ∈ U i, ‖f z‖₊ ≤ pw (-((c i + E) * k))

theorem psh_iff : Psh V φ ↔ ∀ ε > 0, Rough V φ ε := by
  simp only [Psh, Rough, le_rpow_iff, rpow_le_iff]; exact forall₂_comm

namespace Rough

theorem subset (h : Rough V σ E) (l : U ⊆ V) : Rough U σ E := fun x m ι _ W c k =>
  (h x (l m) ι W c fun i => ⟨(k i).1, (k i).2.1.trans l, (k i).2.2⟩).imp fun _ => .imp_left (analytic_mono₂ · l)

theorem of_touch (h : ∀ x ∈ V, ∃ φ, Rough V φ E ∧ σ x ≤ φ x + D ∧ ∀ z ∈ V, φ z ≤ σ z + D) : Rough V σ (E + D) := fun x m ι _ W c k => by
  obtain ⟨φ, h, a, b⟩ := h x m
  obtain ⟨f, o, t, p, u, v⟩ := h x m ι W (c · + D) fun i => ⟨(k i).1, (k i).2.1, fun z m => by grw [b z ((k i).2.1 m), (k i).2.2 z m]⟩
  exact ⟨f, o, t, p, u.trans' (negPower_anti (by nlinarith)), fun i z m => (v i z m).trans (negPower_anti (by linarith))⟩

theorem mono (h : Rough V σ E) (l : E ≤ D) : Rough V σ D := by
  simpa using of_touch (σ := σ) (D := D - E) fun x _ => ⟨σ, h, by linarith, fun _ _ => by linarith⟩

theorem congr (h : Rough V φ E) (e : ∀ z ∈ V, φ z = σ z) : Rough V σ E := by
  simpa using of_touch (σ := σ) (D := 0) fun x m => ⟨φ, h, by simp [e x m], fun z m => by simp [e z m]⟩

theorem add (h : Rough V σ E) (H : Harmonic V G) (l : E < D) : Rough V (fun z => σ z + G z) D := fun x m ι _ W c k => by
  obtain ⟨ε, p, rfl⟩ : ∃ ε > 0, D = E + 4 * ε := ⟨(D - E) / 4, by linarith, by ring⟩
  obtain ⟨t, ⟨g, a, e⟩, q, (o : 1 ≤ ε * t)⟩ := ((H.eventually p).and ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop p).eventually_ge_atTop 1))).exists
  obtain ⟨⟨R, r⟩, S, s⟩ := And.intro H.bdd (H.const_mul (-1)).bdd
  obtain ⟨f, b, u, pos, lo, hi⟩ := h x m (ι × Icc ⌈(ε - R) * t⌉ ⌈(ε + S) * t⌉) (fun i => {z ∈ W i.1 | pw (i.2.1 : ℚ) ≤ ‖g z‖₊}) (fun i => c i.1 + ε + i.2.1 / t) fun ⟨i, j⟩ =>
    ⟨affinoid_ge (k i).1 (analytic_mono₂ a (k i).2.1) _, fun z m => (k i).2.1 m.1, fun z m => by
      have := negPower_le_negPower.1 (m.2.trans (e z ((k i).2.1 m.1)).2)
      rw [← neg_mul, ← le_div_iff₀ q, Rat.cast_intCast] at this; linarith [(k i).2.2 z m.1]⟩
  obtain ⟨M, ⟨f', b', e'⟩, one⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually (H.eventually p)).and (eventually_gt_atTop 0)).exists
  refine ⟨_, analytic_mul₂ (analytic_pow b M) b', u * M, by positivity, ?_, fun i z w => ?_⟩ <;> rw [nnnorm_mul, nnnorm_pow]
  · grw [← lo, ← (e' x m).1, negPower_pow, ← pw_add]; exact negPower_anti (by linarith [show 0 ≤ ε * (u * M) by positivity])
  have m := (k i).2.1 w
  have j : ⌈(ε - G z) * t⌉ ∈ Icc ⌈(ε - R) * t⌉ ⌈(ε + S) * t⌉ := by constructor <;> gcongr ⌈?_ * _⌉ <;> linarith [r z m, s z m]
  have y : ⌈(ε - G z) * t⌉ / t ≤ 2 * ε - G z := (div_le_iff₀ q).2 (by linarith [Int.ceil_lt_add_one ((ε - G z) * t)])
  grw [hi (i, ⟨_, j⟩) z ⟨w, (e z m).1.trans' (negPower_anti (by push_cast; linarith [Int.le_ceil ((ε - G z) * t)]))⟩, (e' z m).2, negPower_pow, ← pw_add]
  exact negPower_anti (by linarith [mul_le_mul_of_nonneg_right y (show 0 ≤ u * M by positivity)])

theorem of_analytic (h : Analytic V g) (H : Harmonic V G) {k : ℝ} (p : 0 < k) (e : 0 < E) : Rough V (fun z => lg (max ‖g z‖₊ (pw (-(G z * k)))) / k) E := by
  intro x m ι _ W c l
  have o (z) : max ‖g z‖₊ (pw (-(G z * k))) ≠ 0 := (lt_max_of_lt_right (negPower_pos _)).ne'
  simp only [div_le_iff₀ p, log_le_iff_le_powNeg (o _), max_le_iff] at l
  obtain b | b := le_total (pw (-(G x * k))) ‖g x‖₊
  · refine ⟨g, h, k, p, (max_eq_left b).le.trans' ((le_log_iff (o x)).1 ?_), fun i z m => ((l i).2.2 z m).1.trans (negPower_anti (by nlinarith))⟩
    rw [← le_div_iff₀ p]; linarith
  obtain ⟨t, ⟨f, a, u⟩, q⟩ := ((H.eventually e).and (eventually_gt_atTop 0)).exists
  refine ⟨f, a, t, q, by simpa [b, p.ne'] using (u x m).1, fun i z m => (u z ((l i).2.1 m)).2.trans ?_⟩
  simpa [p, q] using ((l i).2.2 z m).2

end Rough

theorem Psh.subset (h : Psh V φ) (l : U ⊆ V) : Psh U φ := psh_iff.2 fun ε p => (psh_iff.1 h ε p).subset l
theorem Psh.congr (h : Psh V φ) (e : ∀ z ∈ V, φ z = σ z) : Psh V σ := psh_iff.2 fun ε p => (psh_iff.1 h ε p).congr e
theorem Psh.add (h : Psh V φ) (k : Harmonic V G) : Psh V fun z => φ z + G z := psh_iff.2 fun _ p => (psh_iff.1 h _ (half_pos p)).add k (half_lt_self p)

theorem NearPsh.rough : NearPsh V σ E → E < D → Rough V σ D := fun ⟨φ, h, e⟩ l => by
  simpa using Rough.of_touch (σ := σ) (D := E) fun x m => ⟨φ, psh_iff.1 h _ (sub_pos.2 l), by linarith [abs_le.1 (e x m)], fun z m => by linarith [abs_le.1 (e z m)]⟩

end SteinbergForms.Leaf.Potential
