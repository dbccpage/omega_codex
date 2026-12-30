import Gln.GaussianModel.MaassForms.Variety.Degree.Main
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Castelnuovo

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Yomdin
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X K V Z : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ Λ Λ' : ℝ}

theorem yomdin_one {i : ι} {s : ℝ} (x : 𝓕.Rational X) (v : 𝓕.Even V a) (p : ∀ n, 0 < κ n) (c0 : 0 < c) (full : 𝓕.hullIn X κ c = c)
    (s0 : 0 < s) (d : 𝓕.deg X i ≤ s) (e : 0 < ε) : ∃ Λ > 0, c * a i / s - ε ≤ 𝓕.hullIn (X * V) κ Λ := by
  obtain a0 | a0 := le_or_gt (a i) 0
  · refine ⟨1, one_pos, le_trans (b := 0) ?_ (ge_of_tendsto' (tendsto_hullIn (x.over.mul v.over) p zero_le_one) fun n => ?_)⟩
    · linear_combination c / s * a0 + e.le
    · exact div_nonneg (Sys.hull_nonneg (by simpa using (p n).le)) (p n).le
  have w : Axes 𝓕 {i} (fun n _ => V n) fun _ => a := ⟨by simpa using fun _ => a0, fun ε e => by simpa using v.over.and (v.even i ε e)⟩
  have := w.yomdin (b := fun _ => s) x.over p c0 full (by simpa) (by simpa using fun Λ => (x.tilt_le i Λ).trans d) le_rfl
  simp only [Finset.prod_singleton, ← mul_div_assoc, ← div_div_eq_mul_div, zero_mul, ← Pi.mul_def] at this
  rw [hullIn_div (x.over.mul v.over) p (by positivity) (by positivity), zero_add, ← div_le_iff₀' (by positivity)] at this
  exact ⟨_, by positivity, le_trans (by simpa [div_div_eq_mul_div] using e.le) this⟩

theorem yomdin_at (s : Finset ι) {V : ∀ n, ι → Sys (Ω n)} {t : I → ι → ℝ} (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c)
    (full : 𝓕.hullIn X κ c = c) (b0 : ∀ i ∈ s, 0 < b i) (d : ∀ i ∈ s, ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ b i) (t0 : ∀ n, ∀ i ∈ s, 0 < t n i)
    (v : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) :
    c ≤ 𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i / b i) ((Fintype.card ι + 1) * c) := by
  have w := Axes.of_box t0 v
  refine le_trans (by simpa using w.yomdin x p c0 full b0 d le_rfl) (hullIn_mono (Λ := (s.card + 1) * c) (w.mul x)
    (fun n => mul_pos (p n) (Finset.prod_pos fun i m => div_pos (t0 n i m) (b0 i m))) (by positivity) ?_)
  gcongr; exact s.card_le_univ

theorem yomdin (s : Finset ι) {V : ∀ n, ι → Sys (Ω n)} {t : I → ι → ℝ} (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c)
    (full : 𝓕.hullIn X κ c = c) (b0 : ∀ i ∈ s, 0 < b i) (d : ∀ i ∈ s, ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ b i) (t0 : ∀ n, ∀ i ∈ s, 0 < t n i)
    (v : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) (e : 0 < ε) :
    ∃ Λ > 0, c - ε ≤ 𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i / b i) Λ :=
  ⟨_, by positivity, (sub_le_self _ e.le).trans (yomdin_at s x p c0 full b0 d t0 v)⟩

theorem absorbed_of_mean {T} (box : 𝓕.Box T a) (a0 : ∀ i, 0 < a i) (p : ∀ n, 0 < κ n) (full : 𝓕.hullIn T κ (∏ i, a i) = ∏ i, a i) (x : 𝓕.Over X)
    (h : ∀ Λ > 0, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (V : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧
      Height.IsBox (𝓕.term n).height V (fun i => t i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧
        (T n * X n * ∏ i, V i).hull (𝓕.const n) (Λ * (κ n * ∏ i, t i)) ≤ (1 + ε) * (κ n * ∏ i, t i)) : 𝓕.Absorbed (T * X) κ := by
  have o := box.even.over
  have q := Finset.prod_pos (s := .univ) fun i _ => a0 i
  obtain ⟨V, t, v, f⟩ := exists_boxes (𝓕 := 𝓕) fun ε e => (h (Fintype.card ι + 2) (by positivity) ε e).mono fun n => Exists₂.imp fun V t h =>
    ⟨h.1, h.2.1, sub_le_iff_le_add'.2 ((div_le_iff₀ (mul_pos (p n) (Finset.prod_pos fun i _ => h.1 i))).2 h.2.2)⟩
  have w := v.axes .univ
  have lim {Λ} := tendsto_hullIn (Λ := Λ) (w.mul (o.mul x)) (w.unit p)
  have le {Λ Λ'} (l : 0 ≤ Λ) (l' : Λ ≤ Λ') := (le_of_tendsto_of_tendsto (tendsto_hullIn (w.mul o) (w.unit p) l) (lim l) (by
    filter_upwards [w.mul o, x] with n o x
    rw [Pi.mul_apply, mul_right_comm]
    exact div_le_div_of_nonneg_right (Sys.hull_le_mul (𝓕.term n).rich o.1 x (mul_nonneg l (w.unit p n).le)) (w.unit p n).le)).trans
      (hullIn_mono (w.mul (o.mul x)) (w.unit p) l l')
  replace f := sub_nonpos.1 (f ((lim (by positivity)).sub_const 1))
  refine (absorbed_iff (o.mul x) p).2 ⟨V, t, v, sub_nonpos.2 (((hullIn_mono (w.mul (o.mul x)) (w.unit p) zero_le_two (by simp)).trans f).trans
    (le_of_forall_pos_le_add fun ε e => ?_))⟩
  have := w.yomdin o p q full (fun i _ => a0 i) (fun i _ => box.even.tilt_le i) e.le
  simp only [Finset.prod_div_distrib, ← mul_div_assoc] at this
  rw [hullIn_div (w.mul o) (w.unit p) q q.le, hullIn_div (w.mul o) (w.unit p) q (by positivity), div_self q.ne', mul_div_cancel_right₀ _ q.ne',
    Finset.card_univ] at this
  grw [le zero_le_one le_rfl, (le (Λ := Fintype.card ι + 1) (by positivity) (by simp)).trans f] at this
  exact le_of_mul_le_mul_left (by linarith) (mul_pos e q)

theorem Absorbed.sub (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Over X) (s : 0 < σ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) : 𝓕.Absorbed K κ := by
  obtain ⟨V, t, v, f⟩ := (absorbed_iff x p).1 h
  exact (absorbed_iff (x.of_share s k) p).2 ⟨V, t, v, f.sub_mul x (v.axes _).prod ((v.axes _).unit p) s k⟩

theorem Absorbed.incl (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Over X) (k : 𝓕.Over K) (i : 𝓕.Incl K X) : 𝓕.Absorbed K κ := by
  obtain ⟨V, t, v, f⟩ := (absorbed_iff x p).1 h
  have w := v.axes .univ
  exact (absorbed_iff k p).2 ⟨V, t, v, f.incl (w.mul x) (w.unit p) (w.mul k) (i.mul_right w.prod)⟩

theorem Absorbed.castelnuovo (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Rational X) (full : 𝓕.hullIn X κ c = c) : c ≤ ∏ i, 𝓕.deg X i := by
  obtain ⟨V, t, v, f⟩ := (absorbed_iff x.over p).1 h
  exact f.castelnuovo (v.axes _) x.over p full fun i _ => x.tilt_le i

theorem Absorbed.hullIn_le (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Over X) (s : 0 < σ)
    (d : ∀ K : ∀ n, Sys (Ω n), (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) → 𝓕.Rational K ∧ ∀ i, 𝓕.deg K i ≤ b i)
    (l : ∏ i, b i ≤ Λ) (l' : Λ ≤ Λ') (l0 : 0 ≤ Λ := by positivity) : 𝓕.hullIn X κ Λ' ≤ 𝓕.hullIn X κ Λ + σ * (Λ' - Λ) := by
  obtain ⟨V, t, v, f⟩ := (absorbed_iff x p).1 h
  exact f.hullIn_le (v.axes _) x p s (fun K k i _ Λ => ((d K k).1.tilt_le i Λ).trans ((d K k).2 i)) l0 l l'

theorem Absorbed.even_mul (h : 𝓕.Absorbed (X * Z) κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Even X a) (z : 𝓕.Rational Z) (s : 0 < σ)
    (l : ∏ i, (a i + 𝓕.deg Z i / σ) ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hullIn (X * Z) κ Λ' ≤ 𝓕.hullIn (X * Z) κ Λ + σ * (Λ' - Λ) :=
  h.hullIn_le p (x.over.mul z.over) s (fun _ => x.sub_mul z s) l l'
    ((Finset.prod_nonneg fun i _ => add_nonneg (x.nonneg i) (div_nonneg (deg_nonneg Z i) s.le)).trans l)

theorem Absorbed.even (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Even X a) (l : ∏ i, a i ≤ Λ) :
    𝓕.hullIn X κ Λ = 𝓕.hullIn X κ (∏ i, a i) :=
  have l0 := Finset.prod_nonneg fun i _ => x.nonneg i
  hullIn_eq x.over p l0 l fun _ s => h.hullIn_le p x.over s (fun _ => x.sub s) le_rfl l l0

theorem Absorbed.even_box [DecidableEq ι] (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Even X a) :
    ∃ (V : ∀ n, ι → Sys (Ω n)) (t : I → ι → ℝ), (∀ n i, 0 < t n i) ∧
      (∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) ∧
      ∀ (s : Finset ι) (Λ : ℝ), ∏ i ∈ sᶜ, a i ≤ Λ → 𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i) Λ =
        𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i) (∏ i ∈ sᶜ, a i) := by
  obtain ⟨V, t, v, f⟩ := (absorbed_iff x.over p).1 h
  refine ⟨V, t, v.pos, v.box, fun s Λ l => ?_⟩
  have l0 := Finset.prod_nonneg (s := sᶜ) fun i _ => x.nonneg i
  have w := v.axes s
  exact hullIn_eq (w.mul x.over) (w.unit p) l0 l fun σ σ0 => Flat.hullIn_le (by simpa only [mul_assoc, Finset.prod_mul_prod_compl]) (v.axes sᶜ)
    (w.mul x.over) (w.unit p) σ0 (fun K k i m => v.tilt_sub x (Finset.mem_compl.1 m) σ0 k) l0 le_rfl l

end
end Maass.Varieties
