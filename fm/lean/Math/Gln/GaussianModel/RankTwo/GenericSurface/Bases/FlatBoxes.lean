import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SmallBases

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {ε y z : ℝ}

theorem hull_box (e0 : 0 < ε) (e1 : ε ≤ 1) (y0 : 0 < y) (R : ℝ) : ∃ η > 0, ∀ B a, Height.IsBox V.height B a η η → (∀ i, 5 / ε * y ≤ a i ∧ a i ≤ R) →
    ∀ Λ ≥ 0, |V.hull (∏ i, B i) (fun _ => y) Λ - min (∏ i, a i) Λ| ≤ ε * Λ := by
  by_contra! H
  obtain ⟨η, η0, small⟩ := exists_errors V.family
  choose B a box mem Λ z bad using fun n => H _ (η0 n)
  obtain ⟨b, m, t⟩ : ∃ b : Fin 2 → ℝ, (∀ i, 5 / ε * y ≤ b i) ∧ ∀ i, Tendsto (a · i) V.family.𝒰 (𝓝 (b i)) :=
    ⟨_, fun i => (V.family.lim_mem (.of_forall (mem · i))).1, fun i => V.family.tendsto_lim (.of_forall (mem · i))⟩
  have b0 (i) : 0 < b i := (m i).trans_lt' (by positivity)
  have x : V.family.Box (fun n => ∏ i, B n i) b :=
    box_of_factors (V := fun i n => B n i) (even_of_isBox (𝓕 := V.family) (V := B) (d := a) t
      fun δ d => (small δ d).mono fun n l => by simp only [Variety.family_unit, mul_one]; exact (box n).mono l.2 l.2) (.of_forall fun _ => rfl)
  have w (n) := Sys.Over.prod (s := .univ) fun i _ => (box n).over i
  obtain ⟨W, e⟩ : ∃ W : ℕ → _, ∀ n, ∏ i, B n i = W n := ⟨_, fun _ => rfl⟩
  simp only [e] at x w bad
  obtain ⟨T, κ, pad, H⟩ := exists_isPad (X := fun j : Option ℕ => fun n => W (j.getD n)) (𝓕 := V.family)
    (fun _ => .of_forall fun _ => w _) fun _ => y0
  have o (m) := pad.box.even.over.mul (over_family (w m))
  have eq (m) {Λ} (z : 0 ≤ Λ) : V.hull (W m) (fun _ => y) Λ = V.family.hullIn (T * fun _ => W m) κ Λ :=
    (((H (some m)).2 Λ z).trans (hullAt_family (X := W m))).symm
  have lim {Λ} (z : 0 ≤ Λ) : Tendsto (fun n => V.hull (W n) (fun _ => y) Λ) V.family.𝒰 (𝓝 (V.family.hullIn (T * W) κ Λ)) := by
    rw [show V.family.hullIn (T * W) κ Λ = _ from (H none).2 Λ z]
    simpa [hullAt] using V.family.tendsto_lim (a := 0) (b := Λ) (f := fun n => V.hull (W n) (fun _ => y) Λ)
      (.of_forall fun n => eq n z ▸ ⟨hullIn_nonneg (o n) pad.unit_pos z, hullIn_le (o n) pad.unit_pos z⟩)
  have p0 := Finset.prod_pos (s := .univ) fun i _ => b0 i
  have tp := tendsto_finsetProd .univ fun i _ => t i
  have ev := (pad.box.mul x).even
  have lo := Stable.le_hullIn_mul (X := T * W) pad x b0 (.of_forall fun _ => rfl) ev (H none).1
  have hi {Λ} := Absorbed.even (Λ := Λ) (X := T * W) (H none).1 pad.unit_pos ev
  obtain ⟨p, ep, p₁, p₂⟩ : ∃ p, ∏ i, ((fun _ => y) + b : Fin 2 → ℝ) i = p ∧ ∏ i, b i < p ∧ p < (1 + ε / 2) * ∏ i, b i := by
    have l (i) : y + b i ≤ (1 + ε / 5) * b i := by linear_combination ε / 5 * m i - y * div_self e0.ne'
    have := b0 0; have := b0 1
    refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [Fin.prod_univ_two, Pi.add_apply]
    · gcongr <;> linarith
    · grw [l, l]; linear_combination b 0 * b 1 * (ε / 25 * e1 + 3 / 50 * e0)
  rw [ep] at lo hi
  have p1 := p0.trans p₁
  have L0 : 0 < 4 * p / ε := by positivity
  replace hi := (hi (Λ := 4 * p / ε) (by grw [e1]; linarith only [p1])).trans_le (hullIn_le ev.over pad.unit_pos p1.le)
  obtain ⟨n, ⟨l₁, l₂⟩, u₁, u₂⟩ := ((((lim p1.le).eventually_const_le (u := (1 - ε) * p) (by nlinarith only [lo, p₁, p₂, p0, e0])).and (tp.eventually_le_const p₁)).and
    (((lim L0.le).eventually_lt (tp.const_mul _) (hi.trans_lt p₂)).and ((lim L0.le).eventually_le_const (u := 2 * p) (by linarith only [hi, p1])))).exists
  replace z := z n
  have c {s t} (s0 : 0 ≤ s) (t0 : 0 < t) (l : s ≤ t) : s / t * V.hull (W n) (fun _ => y) t ≤ V.hull (W n) (fun _ => y) s ∧
      V.hull (W n) (fun _ => y) s ≤ V.hull (W n) (fun _ => y) t := by
    rw [eq n s0, eq n t0.le]
    exact ⟨(mul_hullIn_le (o n) pad.unit_pos t0.le (by positivity) (div_le_one_of_le₀ l t0.le)).trans_eq (by rw [div_mul_cancel₀ _ t0.ne']), hullIn_mono (o n) pad.unit_pos s0 l⟩
  refine (bad n).not_ge (abs_le.2 ⟨?_, ?_⟩)
  · obtain l | l := le_total (Λ n) p
    · linear_combination (c z p1 l).1 + Λ n / p * l₁ + min_le_right (∏ i, a n i) (Λ n) - (1 - ε) * Λ n * div_self p1.ne'
    · linear_combination (c p1.le (p1.trans_le l) l).2 + l₁ + l₂ + min_le_left (∏ i, a n i) (Λ n) + ε * l
  obtain l | l := le_total (Λ n) (∏ i, a n i)
  · rw [min_eq_right l, eq n z]; linear_combination hullIn_le (o n) pad.unit_pos z + ε * z.le
  rw [min_eq_left l]
  obtain r | r := le_total (Λ n) (4 * p / ε)
  · linear_combination (c z L0 r).2 + u₁.le + ε / 2 * (l + z.le)
  have Λ0 := L0.trans_le r
  grw [(le_div_iff₀' (by positivity)).2 ((c L0.le Λ0 r).1.trans u₂), ← Finset.prod_nonneg fun i _ => (mem n i).1.trans' (by positivity)]
  exact le_trans (le_of_eq (by field)) (half_le_self (by positivity))

theorem _root_.Maass.Variety.IsBaseAt.near_box (e0 : 0 < ε) (e1 : ε ≤ 1) (y0 : 0 < y) (le : y ≤ z) (R : ℝ) : ∃ η > 0, ∀ {t O κ B a}, V.IsBaseAt t y z ε O κ →
    Height.IsBox V.height B a η η → ∏ i, B i ∈ t → (∀ i, 5 / ε * z ≤ a i ∧ a i ≤ R) →
      ∀ Λ ≥ 0, |(O * ∏ i, B i).hull V.const (Λ * κ) / κ - min (∏ i, a i) Λ| ≤ 2 * ε * Λ := by
  obtain ⟨η, p, h⟩ := hull_box V e0 e1 y0 R
  obtain ⟨η', p', h'⟩ := hull_box V e0 e1 (y0.trans_le le) R
  refine ⟨_, lt_min p p', fun {t O κ B a} b v m d Λ l => ?_⟩
  have o := Sys.Over.prod (s := .univ) fun i _ => v.over i
  have := (abs_le.1 (h B a (v.mono (by simp) (by simp)) (fun i => ⟨by grw [le, (d i).1], (d i).2⟩) Λ l)).1
  have := (abs_le.1 (h' B a (v.mono (by simp) (by simp)) d Λ l)).2
  exact abs_le.2 ⟨by linarith [b.lower o (fun _ => ⟨y0, le_rfl⟩) l], by linarith [b.upper m o (fun _ => le_rfl) l]⟩

end RankTwoForms.Bases
