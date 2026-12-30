import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.ThinPoints
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Main

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {X M : ℕ → Sys Ω} {K K' Z : ℕ → List V.points.Pt → Sys Ω} {p : ℕ → Sys Ω × ℝ}
  {a b c Λ : ℝ}

def bases : Filter (ℕ → Sys Ω × ℝ) := 𝓕.slow.bind fun k => 𝓕.pads fun n => 𝓕.unit n / k n

instance : (bases 𝓕).NeBot := (frequently_true_iff_neBot _).1 fun h => by
  obtain ⟨k, h, w⟩ := ((eventually_bind.1 h).and 𝓕.slow_width_pos).exists
  have := 𝓕.neBot_pads w
  simpa using h.exists

instance : CountableInterFilter (bases 𝓕) :=
  ⟨fun _ c h => ((eventually_countable_ball (l := 𝓕.slow) c).2 h).mono fun _ h => (countable_sInter_mem (l := 𝓕.pads _) c).2 h⟩

variable [Complete Ω]

theorem bases_isBase : ∀ᶠ p in bases 𝓕, 𝓕.IsBase p := (slow_pads fun _ : Unit => .one).mono fun _ h => h.mono fun _ h => h.1

variable {𝓕}

theorem null_const (q : ∀ᶠ n in 𝓕.𝒰, (X n).Over V.const V.const) : 𝓕.Null X :=
  (one_mul X ▸ covers_mul_const .one q).null .one (q.mono fun _ q => q.mono le_rfl V.le)

theorem eventually_bases_dominate (x : 𝓕.Over X) : ∀ᶠ p in bases 𝓕, 𝓕.Late p X := eventually_slow_pads_stable x

theorem bases_of_pads {R : ℕ → Sys Ω × ℝ → Prop} (h : ∀ η : ℚ, 0 < η → ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), R n p) :
    ∀ᶠ p in bases 𝓕, ∀ᶠ n in 𝓕.𝒰, R n (p n) :=
  (slow_of_eventually (p := fun j n => ∀ᶠ p in V.pads (𝓕.unit n / j), R n p) ((eventually_gt_atTop 0).mono fun j z => by
    simpa [inv_mul_eq_div] using h (j : ℚ)⁻¹ (by positivity))).mono fun _ => pads_of_eventually

attribute [irreducible] bases

theorem chord_le (x : 𝓕.Rational X) (a0 : 0 ≤ a) (l : a ≤ b) (b0 : 0 < b) (h : a ^ 2 ≤ 𝓕.hull X (a ^ 2)) :
    a * b + 𝓕.hull X (b ^ 2) ≤ (a + b) * √(𝓕.vol X) := by
  have e : b / a * a ^ 2 = a * b := by obtain rfl | z := eq_or_ne a 0; exacts [by simp, by field]
  have := sum_hull_le (s := .univ) (c := ![b / a / (a + b), 1 / (a + b)]) (Λ := ![a ^ 2, b ^ 2]) x
    (fun i _ => by fin_cases i <;> simp <;> positivity) (fun i _ => by fin_cases i <;> simp <;> positivity) fun u u0 => by
      obtain ⟨u, z, rfl⟩ : ∃ v, 0 ≤ v ∧ v ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt u0⟩
      suffices b / a * min (u ^ 2) (a ^ 2) + min (u ^ 2) (b ^ 2) ≤ (a + b) * u by
        simp only [Fin.sum_univ_two, Matrix.cons_val, Real.sqrt_sq z]
        linear_combination (norm := (apply le_of_eq; field)) this / (a + b)
      obtain o | o := lt_or_ge u a
      · have := z.trans_lt o
        grw [min_le_left, min_le_left, show u ^ 2 ≤ a * u by nlinarith]; exact le_of_eq (by field)
      grw [min_le_right (u ^ 2) (a ^ 2), e]
      obtain o' | o' := le_total u b
      · grw [min_le_left]; nlinarith
      · grw [min_le_right]; nlinarith
  simp only [Fin.sum_univ_two, Matrix.cons_val] at this
  grw [← this, ← h, ← e]
  generalize b / a = c
  exact le_of_eq (by field)

theorem le_vol_of_chord (x : 𝓕.Rational X) (a0 : 0 ≤ a) (l : a ≤ 1) (b0 : 0 < b) (h : a ^ 2 * b ≤ 𝓕.hull X (a ^ 2 * b)) (h' : b ≤ 𝓕.hull X b + c) :
    b - 2 * c / (1 + a) ≤ 𝓕.vol X := by
  obtain ⟨b, z, rfl⟩ : ∃ v, 0 < v ∧ v ^ 2 = b := ⟨_, Real.sqrt_pos.2 b0, Real.sq_sqrt b0.le⟩
  have := chord_le (a := a * b) x (by positivity) (mul_le_of_le_one_left z.le l) z (by rwa [mul_pow])
  rw [← Real.sq_sqrt (vol_nonneg x)]
  linear_combination (norm := (apply le_of_eq; field)) 2 / (1 + a) * (this + h') + sq_nonneg (√(𝓕.vol X) - b)

namespace Packing
variable (P : Packing) (𝓕)

protected def Vanishes (t : ℝ) (X : ℕ → Sys Ω) (K : ℕ → List V.points.Pt → Sys Ω) : Prop :=
  ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Vanishes V (P.order 𝓕 t n) (P.J n) (ε * (X n).rank) (X n) (K n)

structure IsIdeal (t : ℝ) (X : ℕ → Sys Ω) (K : ℕ → List V.points.Pt → Sys Ω) : Prop where
  «over» : 𝓕.Over X
  vanishes : P.Vanishes 𝓕 t X K
  generates : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n, (1 - ε) * (X n).rank ≤ (K n E).rank

def Tight (p : ℕ → Sys Ω × ℝ) (c : ℝ) (X : ℕ → Sys Ω) (K : ℕ → List V.points.Pt → Sys Ω) : Prop :=
  ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n, (X n).size - (K n E).size ≤ (c + ε) * ((p n).2 * 𝓕.unit n ^ 2) * (X n).rank

variable {P 𝓕}

section
variable {t : ℝ}

theorem exists_vanishes {R : ℝ → ℕ → (List V.points.Pt → Sys Ω) → Prop}
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ K, Vanishes V (P.order 𝓕 t n) (P.J n) (ε * (X n).rank) (X n) K ∧ R ε n K) :
    ∃ K, P.Vanishes 𝓕 t X K ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ δ ≤ ε, R δ n (K n) := by
  obtain ⟨e, -, z, h⟩ := exists_slow_pos h
  obtain ⟨K, h⟩ := h.choice
  refine ⟨K, fun ε p => ?_, fun ε p => ?_⟩ <;> filter_upwards [h, z.eventually_le_const p] with n h l
  exacts [h.1.mono le_rfl (mul_le_mul_of_nonneg_right l (Sys.rank_nonneg _)), ⟨_, l, h.2⟩]

namespace IsIdeal
variable (h : P.IsIdeal 𝓕 t X K)
include h

theorem hasShare : ∀ᶠ E in P.generic 𝓕, 𝓕.HasShare (fun n => K n (E n)) X 1 := by
  filter_upwards [eventually_forall_pos (fun ε e => seqs_of_eventually (h.generates ε e))
    fun _ _ _ _ l h => h.mono fun n h => by grw [← l, h]; exact Sys.rank_nonneg _] with E g
  obtain ⟨σ, s⟩ := exists_hasShare ((h.vanishes 1 one_pos).mono fun n h => h.isSub (E n))
  rwa [← s.le_one.antisymm (le_of_forall_sub_le fun ε e => ge_of_tendsto s.share ?_)]
  filter_upwards [g ε e, h.over] with n g o using (le_div_iff₀ o.pos).2 g

theorem mul_right (m : 𝓕.Over M) : P.IsIdeal 𝓕 t (X * M) fun n E => K n E * M n := by
  refine ⟨h.over.mul m, fun ε e => ?_, fun ε e => (h.generates ε e).mono fun n g => g.mono fun E g => ?_⟩
  · filter_upwards [h.vanishes ε e, m] with n v m using by simpa [mul_assoc] using v.mul_right m
  · simpa [mul_assoc] using mul_le_mul_of_nonneg_right g (M n).rank_nonneg

theorem mul_left (m : 𝓕.Over M) : P.IsIdeal 𝓕 t (M * X) fun n E => M n * K n E := by simpa only [mul_comm] using h.mul_right m

theorem mul {t'} (h' : P.IsIdeal 𝓕 t' M K') : P.IsIdeal 𝓕 (t + t') (X * M) fun n E => K n E * K' n E := by
  refine ⟨h.over.mul h'.over, fun ε e => ?_, fun ε e => ?_⟩
  · filter_upwards [h.vanishes _ (half_pos e), h'.vanishes _ (half_pos e)] with n v v'
    exact (v.mul v').mono (le_of_eq (by simp only [order]; ring)) (by simp only [Pi.mul_apply, Sys.rank_mul]; linarith)
  filter_upwards [h.generates _ (half_pos e), h'.generates _ (half_pos e), h.vanishes 1 one_pos, h'.vanishes 1 one_pos] with n g g' v v'
  filter_upwards [g, g'] with E g g'
  have := (X n).rank_nonneg; have := (M n).rank_nonneg
  simp only [Pi.mul_apply, Sys.rank_mul]
  linear_combination (M n).rank * g + (X n).rank * g' + mul_nonneg (sub_nonneg.2 (v.isSub E).rank_le) (sub_nonneg.2 (v'.isSub E).rank_le)

theorem sup (v : P.Vanishes 𝓕 t X K') :
    ∃ L, P.IsIdeal 𝓕 t X L ∧ ∀ᶠ n in 𝓕.𝒰, ∀ E, (K n E).IsSub V.const (L n E) ∧ (K' n E).IsSub V.const (L n E) := by
  obtain ⟨L, w, s⟩ := exists_vanishes (P := P) (t := t) (X := X) (R := fun _ n L => ∀ E, (K n E).IsSub V.const (L E) ∧ (K' n E).IsSub V.const (L E))
    fun ε e => ((h.vanishes _ (half_pos e)).and (v _ (half_pos e))).mono fun n h => by simpa only [← add_mul, add_halves] using h.1.sup h.2
  replace s := (s 1 one_pos).mono fun _ h => h.choose_spec.2
  refine ⟨L, ⟨h.over, w, fun ε e => ?_⟩, s⟩
  filter_upwards [s, h.generates ε e] with n s g using g.mono fun E g => g.trans (s E).1.rank_le

theorem slow : ∀ᶠ k in 𝓕.slow, P.IsIdeal (𝓕.scale k) t (fun n => X n ^ k n) fun n E => K n E ^ k n := by
  filter_upwards [slow_pos, slow_tendsto, slow_of_eventually ((eventually_gt_atTop 0).mono fun j z =>
    (h.vanishes ((j : ℝ)⁻¹ ^ 2) (by positivity)).and (h.generates ((j : ℝ)⁻¹ ^ 2) (by positivity)))] with k z t v
  have small (ε : ℝ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, k n * (k n : ℝ)⁻¹ ^ 2 ≤ ε :=
    ((tendsto_inv_atTop_nhds_zero_nat.comp t).eventually_le_const e).mono fun n => le_trans (by have := z n; exact le_of_eq (by dsimp; field))
  refine ⟨h.over.pows k, fun ε e => ?_, fun ε e => ?_⟩ <;> filter_upwards [v, small ε e] with n ⟨v, g⟩ l
  · exact (v.pow _).mono (P.order_scale 𝓕 z ..).le (mul_le_mul_of_nonneg_right l (Sys.rank_nonneg _))
  filter_upwards [g] with E g
  have o : (k n : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (Nat.cast_inv_le_one _)
  have := (X n).rank_nonneg
  have := sub_nonneg.2 o
  grw [Sys.rank_pow, Sys.rank_pow, ← g, mul_pow, ← one_add_mul_sub_le_pow (a := 1 - _) (by linarith), ← l]
  linarith

end IsIdeal
end

namespace Thin
variable {t : ℚ} (h : P.Thin 𝓕) (t0 : 0 < t)
include h t0

theorem eventually_subsystemCodimAtPointsLe (x : 𝓕.Rational X) : ∀ᶠ p in bases 𝓕, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ δ ≤ ε,
    SubsystemCodimAtPointsLe V (P.order 𝓕 t n) (P.J n) δ (P.r n) (t ^ 2 * ((p n).2 * 𝓕.unit n ^ 2)) ((p n).1 * X n) := by
  refine eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ l h => h.mono fun _ => .imp fun _ h => ⟨h.1.trans l, h.2⟩
  refine bases_of_pads (R := fun n p => ∃ δ ≤ ε, SubsystemCodimAtPointsLe V (P.order 𝓕 t n) (P.J n) δ (P.r n) (t ^ 2 * (p.2 * 𝓕.unit n ^ 2)) (p.1 * X n)) fun η w => ?_
  obtain ⟨j, l, z⟩ := ((tendsto_inv_atTop_nhds_zero_nat.eventually_le_const e).and (eventually_gt_atTop 0)).exists
  obtain ⟨C, c⟩ := x.exists_narrow (tolerance_pos V ⟨j, z⟩)
  filter_upwards [c, h ⟨j, z⟩ ⌈C⌉₊ ⟨η, w⟩ ⟨t, t0⟩] with n c h
  filter_upwards [h.cheap (c.mono (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (𝓕.unit_pos n).le) le_rfl)] with p h
  exact ⟨_, l, P.mass 𝓕 .. ▸ h (P.r n)⟩

theorem gain (i : P.IsIdeal 𝓕 t X K) (l : 0 ≤ Λ) : ∀ᶠ E in P.generic 𝓕, 𝓕.hull (fun n => K n (E n)) Λ + t ^ 2 ≤ 𝓕.hull X (Λ + t ^ 2) := by
  simp only [le_iff_forall_pos_le_add (b := 𝓕.hull X _)]
  refine eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith
  have l' : 0 ≤ Λ + t ^ 2 := by positivity
  obtain ⟨j, s, z⟩ := (((tendsto_inv_atTop_nhds_zero_nat.mul_const (1 + Λ + 3 * t ^ 2)).eventually_le_const (by simpa using e)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨η, w, lt⟩ : ∃ η : ℚ, 0 < η ∧ 𝓕.hullAt X η (Λ + t ^ 2) < 𝓕.hull X (Λ + t ^ 2) + (j : ℝ)⁻¹ := by
    obtain ⟨m, a, b⟩ := ((((tendsto_hullAt i.over.sourced l').comp tendsto_inv_nat).eventually_lt_const
      (lt_add_of_pos_right _ (show 0 < (j : ℝ)⁻¹ by positivity))).and (eventually_gt_atTop 0)).exists
    exact ⟨(m : ℚ)⁻¹, by positivity, by simpa using a⟩
  have w' : (0 : ℝ) < η := by positivity
  have := 𝓕.neBot_pads fun n => mul_pos w' (𝓕.unit_pos n)
  obtain ⟨p, pad, d, u⟩ := ((𝓕.eventually_isPad w').and ((pads_of_eventually ((h ⟨j, z⟩ 0 ⟨η, w⟩ ⟨t, t0⟩).mono fun _ h => h.dear)).and
    (pads_of_eventually (eventually_term_lt i.over.sourced w' l' lt)))).exists
  suffices ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n,
      ((p n).1 * K n E).hull V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ) / ((p n).2 * 𝓕.unit n ^ 2) ≤ 𝓕.hull X (Λ + t ^ 2) + ε - t ^ 2 by
    filter_upwards [seqs_of_eventually this, i.hasShare] with E h s
    have o := s.over i.over one_pos
    linarith [pad.hull_le o l, le_of_tendsto (tendsto_hullIn (X := fun n => (p n).1 * K n (E n)) (pad.over.mul o) pad.pos l) h]
  have d0 : 0 < (j : ℝ)⁻¹ := by positivity
  have d1 := sub_nonneg.2 (Nat.cast_inv_le_one (α := ℝ) j)
  simp only [PNat.mk_coe] at d
  generalize (j : ℝ)⁻¹ = δ at *
  have β := (cost_has_pointCodimConstant V).pos
  filter_upwards [d, u, i.vanishes δ d0, i.generates δ d0, i.over, pad.over, pad.pos] with n d u v g x o p0
  have κ := mul_pos p0 (𝓕.sq_unit_pos n)
  filter_upwards [g, v.gain (P.order_pos 𝓕 (by positivity) n) d o (by positivity) (mul_le_of_le_one_left (by positivity) (by linarith))
    (mul_nonneg κ.le l) (P.r n)] with E g h
  have k := Sys.source_mem_mul o.source (v.isSub E).source
  have r (c a b : ℝ) : P.r n * ((1 - δ) * c * a - c * b) = P.r n * c * ((1 - δ) * a - b) := by ring
  have le := Sys.hull_le k (mul_nonneg κ.le l)
  have := Sys.hull_nonneg (X := (p n).1 * K n E) (k := V.const) (mul_nonneg κ.le l)
  rw [r, mass, mul_comm (K n E), mul_comm (X n), ← Sys.rank_mul_hull k (by positivity), (o.mul x).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul,
    mul_comm ((t : ℝ) ^ 2), ← mul_add] at h
  have := o.pos
  have := x.pos
  grw [← g] at h
  dsimp only [term] at u
  generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
  linear_combination (norm := (apply le_of_eq; field)) h / (c * (p n).1.rank * (X n).rank) + u.le + s + δ / c * le + sq_nonneg (δ * t)

theorem le_of_tight (x : 𝓕.Rational X) (i : P.IsIdeal 𝓕 t X Z) (b : 𝓕.IsBase p) (s : 𝓕.Stabilises p X)
    (v : P.Vanishes 𝓕 t (fun n => (p n).1 * X n) K) (le : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n,
      ((p n).1 * X n).size - (K n E).size ≤ c * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n).rank) : t ^ 2 ≤ c := by
  obtain ⟨L, i, sub⟩ := (i.mul_left b.over).sup v
  have grow (j : ℕ) : j * (t ^ 2 - c) ≤ 𝓕.hull X (j * t ^ 2) := by
    induction j with
    | zero => simp [x.over.isHull.zero]
    | succ j ih =>
      have l : (0 : ℝ) ≤ j * t ^ 2 := by positivity
      obtain ⟨E, g, k, le⟩ := ((h.gain t0 i l).and (i.hasShare.and (seqs_of_eventually le))).exists
      rw [b.null.mul_hull x.over (by positivity), ← add_one_mul] at g
      have := s (c := c) l k (by filter_upwards [le, sub] with n le sub using by linarith [(sub (E n)).2.size_le])
      push_cast; linarith
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (t * √(𝓕.vol X))) ((eventually_gt_atTop 0).mono fun j z => ?_))
  have a := chord_le (b := j * t) x le_rfl (by positivity) (by positivity) (by simp [x.over.isHull.zero])
  have b := grow (j ^ 2)
  rw [Nat.cast_pow, ← mul_pow] at b
  linear_combination (norm := (apply le_of_eq; field)) (a + b) / j ^ 2

theorem eventually_codimAtPointsGeCost (x : 𝓕.Rational X) (i : P.IsIdeal 𝓕 t X Z) : ∀ᶠ p in bases 𝓕, ∀ c < (t : ℝ) ^ 2, ∃ δ > 0, ∀ᶠ n in 𝓕.𝒰,
    CodimAtPointsGeCost V (P.order 𝓕 t n) (P.J n) δ (P.r n) (c * ((p n).2 * 𝓕.unit n ^ 2)) ((p n).1 * X n) := by
  filter_upwards [bases_isBase 𝓕, eventually_bases_dominate x.over] with p b s c lt
  by_contra no
  simp only [CodimAtPointsGeCost, not_exists, not_and, ← Ultrafilter.eventually_not, not_forall, not_le, exists_prop, mul_assoc (p _).1] at no
  obtain ⟨e, -, z, no⟩ := exists_slow_pos no
  obtain ⟨Q, no⟩ := no.choice
  obtain ⟨K, no⟩ := no.choice
  have q {F} : ∀ᶠ n in 𝓕.𝒰, (Q n).Over V.const F := no.mono fun _ h => h.1.over
  refine lt.not_ge (h.le_of_tight (K := K) t0 (x.mul (null_const q).rational) (i.mul_right q) b (s.mul_const b x.over q).hull_le_sub (fun ε p => ?_)
    (no.mono fun _ h => h.2.2.mono fun _ h => h.le))
  filter_upwards [no, z.eventually_le_const p] with n h l using h.2.1.mono le_rfl (mul_le_mul_of_nonneg_right l (Sys.rank_nonneg _))

end Thin
end Packing
end SteinbergRankThree.Hodge.Form
