import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Bases

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {F : Boxes 𝓕} {X Z P S M : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {u v u' v' : I → ℝ} {ε δ ζ m m' Λ : ℝ}

open Petridis Stable

theorem exists_relations (o : 𝓕.Over X) (p : ∀ n, 0 < v n) (l : 0 ≤ Λ) (lt : Λ < 1 + ζ) (few : 𝓕.hullIn X v (1 + ζ) - 𝓕.hullIn X v Λ < ζ * (1 + ζ - Λ)) :
    ∀ᶠ n in 𝓕.𝒰, ∃ J : Sys (Ω n), J.IsSub (𝓕.const n) (X n) ∧ J.rank ≤ ζ * (X n).rank ∧ (X n).size - J.size ≤ (1 + ζ) * v n * (X n).rank := by
  have z := l.trans_lt lt
  filter_upwards [o, ((tendsto_hullIn o p z.le).sub (tendsto_hullIn o p l)).eventually_le_const few] with n o few
  have p := p n
  obtain ⟨J, j, e, -, t⟩ := Sys.exists_minimiser o.source (mul_pos z p).le
  have t := t _ (mul_nonneg l p.le)
  rw [o.raw_eq_rank_mul_hull, o.raw_eq_rank_mul_hull] at t
  rw [← sub_div, div_le_iff₀ p] at few
  have := o.pos
  refine ⟨J, j, le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.2 lt) p), ?_⟩
  · linear_combination t + (X n).rank * few
  · linear_combination Sys.raw_le_mul_rank o.source (mul_pos z p).le - e + (1 + ζ) * v n * J.rank_nonneg

theorem step_two (p : 𝓕.Over P) (s : 𝓕.Over S) (o : 𝓕.Over M) (u0 : ∀ n, 0 < u n) (v0 : ∀ n, 0 < v n) (e : 0 < ε) (e1 : ε < 1) (z : 0 < ζ) (m0 : 0 < m)
    (hi : ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (P * M) u Λ = min m Λ) (lo : m' ≤ 𝓕.hullIn (M * S) v m') (large : (1 - ε ^ 2 / 2) * m ≤ m') :
    ∀ᶠ n in 𝓕.𝒰, ∀ Y : Sys (Ω n), Y.IsSub (𝓕.const n) (P n) →
      Tame (𝓕.const n) (S n) (ζ * (P n).rank * (S n).rank) ((1 - ε ^ 2) * (v n / u n) * (S n).rank) Y → Y.rank ≤ 2 * ζ / ε ^ 2 * (P n).rank := by
  have t0 : 0 < 1 - ε ^ 2 := by nlinarith
  have t1 : 0 < 1 - ε ^ 2 / 2 := by nlinarith
  obtain ⟨L, le, eL⟩ : ∃ L, m ≤ L ∧ (1 - ε ^ 2) * L = (1 - ε ^ 2 / 2) * m := ⟨_, (le_div_iff₀ t0).2 (by nlinarith [sq_nonneg ε]), mul_div_cancel₀ _ t0.ne'⟩
  have L0 := m0.trans_le le
  have err := ((tendsto_hullIn (o.mul s) v0 (mul_pos t0 L0).le).const_sub ((1 - ε ^ 2) * L)).add
    (((tendsto_hullIn (p.mul o) u0 L0.le).sub (tendsto_hullIn (p.mul o) u0 m0.le)).const_mul (1 - ε ^ 2))
  rw [hullIn_of_le (o.mul s) v0 lo (mul_pos t0 L0).le (eL.trans_le large), hi _ L0.le, hi _ m0.le] at err
  filter_upwards [p, s, o, err.eventually_le_const (u := ζ * ε ^ 2 * m / 2) (by simp only [min_eq_left le, min_self, sub_self, mul_zero, add_zero]; positivity)] with n p s o err Y y h
  have u0 := u0 n; have v0 := v0 n; have := p.pos; have := o.pos
  have ym := Sys.source_mem_mul y.source o.source
  obtain ⟨K, k, eq, -⟩ := Sys.exists_minimiser ym (mul_pos L0 u0).le
  have l : 0 ≤ (1 - ε ^ 2) * L * v n := by positivity
  have := K.rank_nonneg
  have h₁ := h.le (𝓕.term n).rich y.source s.top o.top k l
  grw [Sys.hull_le (Sys.source_mem_mul k.source s.source) l] at h₁
  have h₂ := (y.mul_right o.source).unnormalisedHull_sub_le (p.mul o).source (mul_pos m0 u0).le (mul_le_mul_of_nonneg_right le u0.le)
  have h₃ := Sys.raw_le_mul_rank ym (mul_pos m0 u0).le
  have h₄ := mul_nonneg (sub_nonneg.2 y.rank_le) (sub_nonneg.2 ((o.mul s).hull_le l))
  simp only [(p.mul o).raw_eq_rank_mul_hull, Sys.rank_mul, eq, Pi.mul_apply] at h₂ h₃ err
  have key : (Y.rank - ζ * (P n).rank) * ((1 - ε ^ 2) * L) ≤ (1 - ε ^ 2) * Y.rank * m + ζ * ε ^ 2 * m / 2 * (P n).rank := by
    linear_combination (norm := exact le_of_eq (by field)) h₁ / (M n).rank / v n + (h₂ + h₃) * (1 - ε ^ 2) / (M n).rank / u n + h₄ / v n + err * (P n).rank
  rw [eL] at key
  linear_combination (norm := exact le_of_eq (by field)) key * 2 / m / ε ^ 2

theorem hull_comparison_of_ratio_le (p : 𝓕.Over P) (s : 𝓕.Over S) (u0 : ∀ n, 0 < u n) (v0 : ∀ n, 0 < v n) (e : 0 ≤ ε) (d : 0 ≤ δ)
    (h : CorankDominated 𝓕 P u' S v' ε) (le : ∀ n, v' n / u' n ≤ (1 + δ) * (v n / u n)) : CorankDominated 𝓕 P u S v (ε + δ) := by
  refine ⟨p, s, u0, v0, ?_⟩
  filter_upwards [h.le, s] with n h s N K o k Λ l
  have := div_nonneg (sub_nonneg.2 k.size_le) (P n * N).rank_nonneg
  obtain c | c := le_total (v n / u n * (((P n * N).size - K.size) / (P n * N).rank)) Λ
  · linear_combination h N K o k Λ l + δ * c + mul_le_mul_of_nonneg_right (le n) this
  · linear_combination c + (s.top.mul o).hull_le l + Λ * (e + d) +
      mul_nonneg (div_nonneg K.rank_nonneg (P n * N).rank_nonneg) (Sys.hull_nonneg (X := S n * K) (k := 𝓕.const n) l)

theorem step_three (p : 𝓕.Over P) (s : 𝓕.Over S) (u0 : ∀ n, 0 < u n) (v0 : ∀ n, 0 < v n) (e : 0 < ε) (e1 : ε < 1) (z : ζ ≤ ε) (tiny : ζ + 2 * ζ / ε ^ 2 < ε ^ 3)
    (full : 𝓕.hullIn P u 1 = 1)
    (few : ∀ᶠ n in 𝓕.𝒰, ∃ J : Sys (Ω n), J.IsSub (𝓕.const n) (P n * S n) ∧ J.rank ≤ ζ * (P n * S n).rank ∧ (P n * S n).size - J.size ≤ (1 + ζ) * v n * (P n * S n).rank)
    (two : ∀ᶠ n in 𝓕.𝒰, ∀ Y : Sys (Ω n), Y.IsSub (𝓕.const n) (P n) →
      Tame (𝓕.const n) (S n) (ζ * (P n).rank * (S n).rank) ((1 - ε ^ 2) * (v n / u n) * (S n).rank) Y → Y.rank ≤ 2 * ζ / ε ^ 2 * (P n).rank) :
    CorankDominated 𝓕 P u S v (3 * ε) := by
  rw [show 3 * ε = ε + ε + ε by ring]
  refine hull_comparison_of_ratio_le (u' := u) (v' := fun n => (1 + ε) * v n) p s u0 v0 (by positivity) e.le ⟨p, s, u0, fun n => mul_pos (by positivity) (v0 n), ?_⟩
    fun n => (mul_div_assoc ..).le
  have t0 : 0 < 1 - ε ^ 2 := by nlinarith
  filter_upwards [p, s, few, two, (((tendsto_hullIn p u0 zero_le_one).const_sub 1).const_mul (1 + ε)).eventually_le_const
    (u := ε ^ 3 - (ζ + 2 * ζ / ε ^ 2)) (by simpa [full])] with n p s ⟨J, j, share, corank⟩ two err N K o k Λ l
  have r := (𝓕.term n).rich
  have u0 := u0 n; have v0 := v0 n; have := p.pos; have := s.pos
  obtain ⟨Y, Y', y, y', h, h', le⟩ := exists_tame r p.top s.top j ((1 - ε ^ 2) * (v n / u n) * (S n).rank) ((1 + ε) * (v n / u n) * (S n).rank)
  rw [Sys.rank_mul] at share corank
  have mono {t Y} (h : Tame (𝓕.const n) (S n) J.rank t Y) : Tame (𝓕.const n) (S n) (ζ * (P n).rank * (S n).rank) t Y := fun M K m k Λ l => by
    have := M.rank_nonneg
    linear_combination h M K m k Λ l + Λ * M.rank * share
  have cost {Y : Sys (Ω n)} (y : Y.IsSub (𝓕.const n) (P n)) := p.raw_eq_rank_mul_hull _ ▸ y.cost_raw_le_size_sub_add_mul_rank (mul_pos one_pos u0).le
  have large : (1 - ε) * (P n).rank ≤ Y'.rank := by
    refine le_of_mul_le_mul_left (a := ε + ε ^ 2) ?_ (by positivity)
    linear_combination (norm := exact le_of_eq (by field)) (le + corank) / v n / (S n).rank + ((1 - ε ^ 2) * cost y + (ε + ε ^ 2) * cost y') / u n +
      err * (P n).rank + two Y y (mono h) + ε ^ 2 * Y.rank_nonneg
  have key := (mono h').hull_le r y' p.top s.top (by positivity) e.le large o k l
  rw [mul_comm N, mul_comm K] at key
  linear_combination key + Λ * z

structure Pad (F : Boxes 𝓕) where
  base : Base F
  width : ι → ℝ
  pos (i) : 0 < width i

abbrev Pad.sys (P : Pad F) := P.base.sys * F.sys P.width

theorem Pad.over (P : Pad F) : 𝓕.Over P.sys := P.base.over _
theorem Pad.prod_pos (P : Pad F) (s) : 0 < ∏ i ∈ s, P.width i := Finset.prod_pos fun i _ => P.pos i

variable [DecidableEq ι]

def Pad.unit (P : Pad F) (s : Finset ι) (n : I) : ℝ := P.base.κ n * ∏ i ∈ sᶜ, P.width i

theorem Pad.unit_pos (P : Pad F) (s n) : 0 < P.unit s n := mul_pos (P.base.pos n) (P.prod_pos _)
@[simp] theorem Pad.unit_univ (P : Pad F) : P.unit .univ = P.base.κ := by ext; simp [unit]

def Boxes.late (F : Boxes 𝓕) (s : Finset ι) : Filter (Pad F) := comap Pad.width (Filter.pi fun i => if i ∈ s then 𝓝 0 else atTop) ⊓
  ⨅ X : {X // 𝓕.Rational X}, 𝓟 {P | P.base.Absorbs X}

variable {s : Finset ι}

theorem eventually_iff_forall_pad_absorbs {p : Pad F → Prop} : (∀ᶠ P in F.late s, p P) ↔ ∃ X, 𝓕.Rational X ∧
    ∀ᶠ a in Filter.pi fun i => if i ∈ s then 𝓝 0 else atTop, ∀ P : Pad F, P.width = a → P.base.Absorbs X → p P := by
  have : Nonempty {X // 𝓕.Rational X} := ⟨1, .one⟩
  rw [Boxes.late, inf_iInf, Filter.Eventually, mem_iInf_of_directed, Subtype.exists]
  · simp only [exists_prop, mem_inf_principal, mem_comap']; rfl
  exact fun X Y => ⟨⟨_, X.2.mul Y.2⟩, inf_le_inf_left _ (principal_mono.2 fun P h => Base.Absorbs.left h X.2.over Y.2.over),
    inf_le_inf_left _ (principal_mono.2 fun P h => Base.Absorbs.right h X.2.over Y.2.over)⟩

instance : (F.late s).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => by
  obtain ⟨X, x, h⟩ := eventually_iff_forall_pad_absorbs.1 m
  obtain ⟨O, o⟩ := F.exists_base x
  have : Tendsto (fun (t : ℝ) i => if i ∈ s then t⁻¹ else t) atTop (Filter.pi fun i => if i ∈ s then 𝓝 0 else atTop) :=
    tendsto_pi.2 fun i => by split; exacts [tendsto_inv_atTop_zero, tendsto_id]
  obtain ⟨t, p, h⟩ := ((eventually_gt_atTop 0).and (this.eventually h)).exists
  exact ⟨_, h ⟨O, fun i => if i ∈ s then t⁻¹ else t, fun i => by positivity⟩ rfl o⟩

theorem eventually_base_absorbs (s) (x : 𝓕.Rational X) : ∀ᶠ P in F.late s, P.base.Absorbs X := eventually_iff_forall_pad_absorbs.2 ⟨X, x, by simp⟩

theorem tendsto_width (s i) : Tendsto (fun P : Pad F => P.width i) (F.late s) (if i ∈ s then 𝓝 0 else atTop) :=
  tendsto_pi.1 (tendsto_comap.mono_left inf_le_left) i

theorem exists_vector (P Q : Pad F) (d : 0 < δ) (free : ∀ i ∈ s, Q.width i ≤ δ * P.width i) (frozen : ∀ i ∉ s, P.width i ≤ δ * Q.width i) :
    ∃ c : ι → ℝ, 0 ≤ c ∧ (∏ i, (P.width + c) i) * ∏ i, (Q.width + P.width) i ≤ ((1 + δ) ^ 2) ^ card ι * ((∏ i, (Q.width + c) i) * ∏ i, P.width i) := by
  refine ⟨fun i => if i ∈ s then P.width i / δ else 0, fun i => by have := P.pos i; dsimp; positivity, ?_⟩
  simp only [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Pi.add_apply]
  gcongr ∏ i, ?_ with i
  · exact fun i _ => by have := P.pos i; have := Q.pos i; positivity
  have := P.pos i; have := Q.pos i
  split
  · grw [show Q.width i + P.width i ≤ (1 + δ) * P.width i by linarith [free i ‹_›], ← this.le]
    exact le_of_eq (by field)
  · grw [show Q.width i + P.width i ≤ (1 + δ) ^ 2 * Q.width i by nlinarith [frozen i ‹_›, mul_pos d this]]
    exact le_of_eq (by ring)

theorem lemma_16_1 (P : Pad F) (s : Finset ι) (e : 0 < ε) : ∃ δ > 0, ∀ Z, 𝓕.Rational Z → (∀ i ∈ s, 𝓕.deg Z i ≤ δ * P.width i) →
    ∀ᶠ Q in F.late s, CorankDominated 𝓕 P.sys (P.unit s) (Q.sys * Z) (Q.unit s) ε := by
  obtain ⟨η, e0, e1, e2⟩ : ∃ η > 0, η < 1 ∧ η ≤ ε / 4 := ⟨min (1 / 2) (ε / 4), by positivity, by norm_num, min_le_right ..⟩
  obtain ⟨ζ, z, tiny⟩ := Degree.exists_small (fun ζ => ζ + 2 * ζ / η ^ 2) (b := η ^ 3) (by simp [e0])
  have z1 : ζ ≤ η := by linarith [show 0 ≤ 2 * ζ / η ^ 2 by positivity, pow_le_of_le_one e0.le e1.le three_ne_zero]
  have near (f : ℝ → ℝ) {b} (h : f 0 < b) (c : Continuous f := by fun_prop) : ∀ᶠ δ in 𝓝[>] 0, f δ < b := (c.continuousWithinAt).eventually_lt_const h
  obtain ⟨δ, d, d₁, d₂, d₃⟩ := (eventually_mem_nhdsWithin.and ((near (fun δ => (1 + δ / (ζ / 2)) ^ card ι) (b := 1 + ζ) (by simpa) (by fun_prop)).and
    ((near (fun δ => (1 - η ^ 2 / 2) * ((1 + δ) ^ 2) ^ card ι) (b := 1) (by simp [e0]) (by fun_prop)).and
    (near (fun δ => (1 + δ) ^ card ι) (b := 1 + (ε - 3 * η)) (by simp; linarith) (by fun_prop))))).exists
  replace d : 0 < δ := d
  refine ⟨δ, d, fun Z r small => ?_⟩
  have widths (i) : ∀ᶠ Q in F.late s, (i ∈ s → Q.width i ≤ δ * P.width i) ∧ (i ∉ s → max (P.width i) (𝓕.deg Z i) ≤ δ * Q.width i) := by
    have t := tendsto_width (F := F) s i
    split at t
    · exact (t.eventually_le_const (mul_pos d (P.pos i))).mono (by tauto)
    · exact ((t.const_mul_atTop d).eventually_ge_atTop (max (P.width i) (𝓕.deg Z i))).mono (by tauto)
  have p := P.base.isPad P.pos
  filter_upwards [eventually_base_absorbs s (p.box.even.rational.mul r), eventually_all.2 widths] with Q ab w
  have q := Q.base.isPad Q.pos
  have os := Q.over.mul r.over
  have a0 := P.prod_pos .univ
  have b0 : 0 < ∏ i, (Q.width + P.width) i := Finset.prod_pos fun i _ => add_pos (Q.pos i) (P.pos i)
  have u0 n := mul_pos (P.base.pos n) a0
  have v0 n := mul_pos (Q.base.pos n) b0
  obtain ⟨c, c0, large⟩ := exists_vector P Q d (fun i => (w i).1) fun i m => le_of_max_le_left ((w i).2 m)
  have m0 (P : Pad F) (i) : 0 < (P.width + c) i := add_pos_of_pos_of_nonneg (P.pos i) (c0 i)
  have m1 (P : Pad F) := Finset.prod_pos (s := .univ) fun i _ => m0 P i
  have mult (P : Pad F) {Λ} (l : 0 ≤ Λ) : 𝓕.hullIn (P.sys * F.sys c) P.base.κ Λ = min (∏ i, (P.width + c) i) Λ :=
    (hullIn_congr ((F.add (a := P.width) (fun i => (P.pos i).le) c0).mono fun n e => by simp [← e, mul_assoc]) (by simp)).trans (P.base.mult (m0 P) l)
  rw [← add_sub_cancel (3 * η) ε]
  refine hull_comparison_of_ratio_le P.over os (P.unit_pos s) (Q.unit_pos s) (by positivity) (by linarith) (step_three P.over os u0 v0 e0 e1 z1 tiny ?_
    (exists_relations (P.over.mul os) v0 (by positivity) d₁ ?_) (step_two (m' := (∏ i, (Q.width + c) i) / ∏ i, (Q.width + P.width) i)
      P.over os (F.over c) u0 v0 e0 e1 z (div_pos (m1 P) a0) (fun Λ l => ?_) ?_ ?_)) fun n => ?_
  · rw [hullIn_unit P.over P.base.pos a0 zero_le_one, one_mul, p.full, div_self a0.ne']
  · have h := (mul_assoc Q.sys P.sys Z ▸ ab.takes.absorbed_pad fun i => (Q.pos i).le).even_mul Q.base.pos (q.box.mul p.box).even r (half_pos z) ?_
      (mul_le_mul_of_nonneg_right d₁.le b0.le)
    swap
    · rw [← Pi.mul_def P.sys, hullIn_unit (P.over.mul os) Q.base.pos b0 (by positivity), hullIn_unit (P.over.mul os) Q.base.pos b0 (by positivity), ← sub_div, div_lt_iff₀ b0,
        mul_left_comm, ← mul_assoc]
      linear_combination h + d₁ * (ζ / 2 * ∏ i, (Q.width + P.width) i)
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with i
    · exact fun i _ => add_nonneg (add_pos (Q.pos i) (P.pos i)).le (div_nonneg (deg_nonneg ..) (by positivity))
    have : 𝓕.deg Z i ≤ δ * (Q.width + P.width) i := by
      have := mul_pos d (P.pos i); have := mul_pos d (Q.pos i); dsimp
      by_cases m : i ∈ s
      exacts [by linarith [small i m], by linarith [le_of_max_le_right ((w i).2 m)]]
    linear_combination this / (ζ / 2)
  · rw [hullIn_unit (P.over.mul (F.over c)) P.base.pos a0 l, mult P (by positivity), ← min_div_div_right a0.le, mul_div_cancel_right₀ _ a0.ne']
  · rw [hullIn_unit ((F.over c).mul os) Q.base.pos b0 (div_pos (m1 Q) b0).le, div_mul_cancel₀ _ b0.ne', mul_left_comm, ← mul_assoc]
    grw [← hullIn_le_mul (Q.over.mul (F.over c)) r.over Q.base.pos (m1 Q).le, mult Q (m1 Q).le, min_self]
  · rw [← mul_div_assoc, div_le_div_iff₀ a0 b0]
    have : 0 < 1 - η ^ 2 / 2 := by nlinarith
    have := m1 Q
    linear_combination (1 - η ^ 2 / 2) * large + d₂ * ((∏ i, (Q.width + c) i) * ∏ i, P.width i)
  · have : ∏ i, (Q.width + P.width) i ≤ ∏ i, (1 + δ) * s.piecewise P.width Q.width i := by
      gcongr with i
      · exact fun i _ => (add_pos (Q.pos i) (P.pos i)).le
      dsimp [Finset.piecewise]; split
      exacts [by linarith [(w i).1 ‹_›], by linarith [le_of_max_le_left ((w i).2 ‹_›)]]
    rw [Finset.prod_mul_distrib, Finset.prod_piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.card_univ] at this
    have _ := P.base.pos n; have _ := Q.base.pos n; have _ := P.prod_pos s; have _ := P.prod_pos sᶜ; have _ := Q.prod_pos sᶜ
    grw [this, d₃]
    rw [Pad.unit, Pad.unit, ← Finset.prod_mul_prod_compl s]
    exact le_of_eq (by field)

end
end Maass.Varieties.Printed.Limits
