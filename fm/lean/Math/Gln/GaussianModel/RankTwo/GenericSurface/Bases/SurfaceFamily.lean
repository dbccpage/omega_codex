import Gln.GaussianModel.MaassForms.Variety.StableHull.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.PresurfaceIsGeneric

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

theorem eventually_grid {α : Type*} {l : Filter α} {f g : α → ℝ → ℝ} {ε : ℝ} (R : ℝ) (e : 0 < ε)
    (lip : ∀ᶠ n in l, ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → f n y ≤ f n x + (y - x) ∧ g n x ≤ g n y) (h : ∀ x ∈ Set.Icc 0 R, ∀ᶠ n in l, f n x ≤ g n x + ε / 2) :
    ∀ᶠ n in l, ∀ x ∈ Set.Icc 0 R, f n x ≤ g n x + ε := by
  have p := half_pos e
  filter_upwards [lip, (Finset.Iic ⌊R / (ε / 2)⌋₊).eventually_all.2 fun j _ => eventually_imp_distrib_left.2 (h (j * (ε / 2)))] with n lip h x ⟨z, le⟩
  have b := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg z p.le))
  have := lip (by positivity) b
  linarith [h ⌊x / (ε / 2)⌋₊ (by simp only [Finset.mem_Iic]; gcongr) ⟨by positivity, b.trans le⟩, (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (x / (ε / 2)))]

theorem padHull_lip {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {p : Sys Ω × ℝ} {X x y} (o : (p.1 * X).Over k F) (k0 : 0 < p.2) (z : 0 ≤ x) (l : x ≤ y) :
    padHull k p X y ≤ padHull k p X x + (y - x) ∧ padHull k p X x ≤ padHull k p X y := by
  unfold padHull
  exact ⟨by grw [o.hull_le_add (Λ := x * p.2) (by positivity) (by gcongr)]; exact le_of_eq (by field), by gcongr⟩

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X T : ∀ n, Sys (Ω n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {ε Λ c : ℝ} {C : ℕ}

theorem exists_errors (𝓕 : Varieties Ω (Fin 2)) : ∃ e : I → ℝ, (∀ n, 0 < e n) ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, e n ≤ ε * 𝓕.unit n ∧ e n ≤ ε := by
  obtain ⟨k, t⟩ := 𝓕.unbounded.out
  have u := 𝓕.unit_pos
  exact ⟨fun n => min (1 / (k n + 1) * 𝓕.unit n) (1 / (k n + 1)), fun n => by have := u n; positivity, fun ε p =>
    ((Stable.tendsto_inv t).eventually_le_const p).mono fun n l => ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right l (u n).le), min_le_of_right_le l⟩⟩

theorem absorbed_of_near (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, 0 < κ n ∧ ∃ V, ∃ D > 0, Height.IsBox (𝓕.term n).height V (fun _ => D) (ε * 𝓕.unit n) ε ∧
    Near (𝓕.const n) (X n * ∏ i, V i) (κ n * D ^ 2) ε) : 𝓕.Absorbed X fun n => κ n * 𝓕.unit n ^ 2 := fun ε e => by
  filter_upwards [h (ε / 3) (by positivity)] with n ⟨k0, V, D, D0, v, near⟩
  have u := 𝓕.unit_pos n
  refine ⟨V, fun _ => D / 𝓕.unit n, fun _ => by positivity, by simpa [u.ne'] using v.mono (by nlinarith) (by linarith), ?_⟩
  grw [Fin.prod_const, show κ n * 𝓕.unit n ^ 2 * (D / 𝓕.unit n) ^ 2 = κ n * D ^ 2 by field, near.le (by positivity), ← near.ge (by positivity) le_rfl]
  linarith

variable [∀ n, Complete (Ω n)]

theorem exists_isPad_absorbed_of_eventually (A : ∀ n, Spanning (𝓕.term n).height C) (a0 : ∀ i, 0 < a i) (x : 𝓕.Over X) {P : ∀ n, Sys (Ω n) × ℝ → Prop}
    (h : ∀ n, ∀ᶠ p in (A n).late fun i => a i * 𝓕.unit n, P n p) : ∃ T κ, 𝓕.IsPad T κ a ∧ 𝓕.Absorbed (T * X) κ ∧ ∀ n, P n (T n, κ n / 𝓕.unit n ^ 2) := by
  obtain ⟨e, e0, small⟩ := exists_errors 𝓕
  have u := 𝓕.unit_pos
  have b0 (n i) := mul_pos (a0 i) (u n)
  have ab (n) (X : Sys (Ω n)) : ∀ᶠ p in (A n).late fun i => a i * 𝓕.unit n, X.Over (𝓕.const n) (𝓕.field n) →
      ∃ V, ∃ D > 0, Height.IsBox (𝓕.term n).height V (fun _ => D) (e n) (e n) ∧ Near (𝓕.const n) (p.1 * X * ∏ i, V i) (p.2 * D ^ 2) (e n) :=
    eventually_imp_distrib_left.2 fun x => have ⟨V, D, D0, v, h⟩ := (A n).exists_isBox_eventually_near (b0 n) x (e0 n) (e0 n); h.mono fun _ h => ⟨V, D, D0, v, h⟩
  choose p h pos late one ax using fun n => ((h n).and (((A n).eventually_alg_and_pos (b0 n)).and
    (((A n).eventually_isApproximatePadding (b0 n) (e0 n) Set.finite_empty).and ((ab n 1).and (ab n (X n)))))).exists
  have k0 (n) := mul_pos (pos n).2 (pow_pos (u n) 2)
  have o : 𝓕.Over fun n => (p n).1 := .of_forall fun n => (pos n).1.1
  have z := (Finset.prod_pos (s := .univ) fun i _ => a0 i).le
  refine ⟨fun n => (p n).1, _, ⟨a0, k0, fun ε e => (small ε e).mono fun n l => (late n).1.imp fun _ v => ⟨v.1.mono l.1 l.2, v.2⟩, (hullIn_le o k0 z).antisymm ?_,
    absorbed_of_near fun ε e => ?_⟩, absorbed_of_near fun ε e => ?_, fun n => by simpa [(u n).ne'] using h n⟩
  · refine Degree.le_of_small (fun ε => 𝓕.hullIn _ _ (∏ i, a i) + ε * ∏ i, a i) (fun ε e => sub_le_iff_le_add.1 <|
      ge_of_tendsto (tendsto_hullIn o k0 z) ((small ε e).mono fun n l => ?_))
    have := (pos n).2
    have b := ((late n).3.mono l.2).ge (Λ := (∏ i, a i) * ((p n).2 * 𝓕.unit n ^ 2))
    rw [Finset.prod_mul_distrib, Fin.prod_const] at b
    rw [le_div_iff₀ (k0 n)]; linarith [b (by positivity) (by linarith)]
  · filter_upwards [small ε e] with n l
    obtain ⟨V, D, D0, v, near⟩ := one n .one
    exact ⟨(pos n).2, V, D, D0, v.mono l.1 l.2, by simpa only [mul_one] using near.mono l.2⟩
  · filter_upwards [small ε e, x] with n l x
    obtain ⟨V, D, D0, v, near⟩ := ax n x
    exact ⟨(pos n).2, V, D, D0, v.mono l.1 l.2, near.mono l.2⟩

theorem eventually_hull_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c) (full : c ≤ 𝓕.hullIn X κ c) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, ∀ Λ ≥ 0, (X n).hull (𝓕.const n) (Λ * κ n) / κ n ≤ 𝓕.hullIn X κ Λ + ε * Λ := by
  let f (Λ : Set.Ioi (0 : ℝ)) := 𝓕.hullIn X κ Λ / Λ
  obtain ⟨⟨R, (R0 : 0 < R)⟩, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf f) e)
  filter_upwards [x, Stable.eventually_hull_le x p R0.le ((div_lt_iff₀ R0).1 best),
    eventually_grid (f := fun n => padHull (𝓕.const n) (1, κ n) (X n)) (g := fun _ => 𝓕.hullIn X κ) R (mul_pos e c0)
      (x.mono fun n o _ _ z l => ⟨(padHull_lip (p := (1, κ n)) (Sys.Over.one.mul o) (p n) z l).1, hullIn_mono x p z l⟩)
      fun Λ z => by simpa [padHull] using (tendsto_hullIn x p z.1).eventually_le_const (lt_add_of_pos_right _ (half_pos (mul_pos e c0)))] with n o far near Λ z
  have k0 := p n
  obtain l | l := le_total Λ c
  · grw [hullIn_of_le x p full z l, o.hull_le (by positivity), mul_div_cancel_right₀ _ k0.ne']; nlinarith
  obtain r | r := le_total Λ R
  · grw [← mul_le_mul_of_nonneg_left l e.le]; simpa [padHull] using near Λ ⟨z, r⟩
  have Λ0 := c0.trans_le l
  grw [ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun Λ => div_nonneg (hullIn_nonneg x p (le_of_lt Λ.2)) (le_of_lt Λ.2)⟩ ⟨Λ, Λ0⟩] at far
  grw [show Λ * κ n = Λ / R * (R * κ n) by field, Sys.hull_mul_le (by positivity) ((one_le_div R0).2 r), far]
  exact le_of_eq (by simp only [f]; field)

def squares (𝓕 : Varieties Ω (Fin 2)) : Filter ((∀ n, Sys (Ω n)) × (I → ℝ)) where
  sets := {s | ∃ Y, 𝓕.Over Y ∧ ∃ a > 0, ∀ T κ, ∀ b ≤ a, 𝓕.IsPad T κ (fun _ => b) → 𝓕.Absorbed (T * Y) κ → (T, κ) ∈ s}
  univ_sets := ⟨1, .one, 1, by simp⟩
  sets_of_superset := fun ⟨Y, y, a, p, h⟩ s => ⟨Y, y, a, p, fun _ _ _ l t b => s (h _ _ _ l t b)⟩
  inter_sets := fun ⟨Y, y, _, p, h⟩ ⟨Z, z, _, p', h'⟩ => ⟨_, y.mul z, _, lt_min p p', fun T κ b l t ab => by
    have o := t.box.even.over
    have f {Y Z} (y : 𝓕.Over Y) (z : 𝓕.Over Z) (ab : 𝓕.Absorbed (T * (Y * Z)) κ) :=
      ab.incl t.unit_pos (o.mul (y.mul z)) (o.mul y) ((incl_mul y z).mul_left o)
    exact ⟨h _ _ _ (l.trans (by simp)) t (f y z ab), h' _ _ _ (l.trans (by simp)) t (f z y (mul_comm Y Z ▸ ab))⟩⟩

instance : (squares 𝓕).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, y, _, p, h⟩ =>
  have ⟨_, _, t, ab⟩ := exists_isPad (fun _ : Unit => y) fun _ : Fin 2 => p; ⟨_, h _ _ _ le_rfl t (ab ()).1⟩

theorem squares_isPad (𝓕 : Varieties Ω (Fin 2)) (e : 0 < ε) : ∀ᶠ p in squares 𝓕, ∃ b ≤ ε, 𝓕.IsPad p.1 p.2 fun _ => b :=
  ⟨1, .one, ε, e, fun _ _ b l t _ => ⟨b, l, t⟩⟩

theorem eventually_squares_backports (t : 𝓕.IsPad T κ a) (e : 0 < ε) : ∀ᶠ p in squares 𝓕, Stable.CorankDominated 𝓕 T κ p.1 p.2 ε := by
  obtain ⟨δ, d0, h⟩ := Stable.exists_corankDominated 𝓕 e
  obtain ⟨c, c0, l⟩ := (eventually_all.2 fun i => eventually_le_nhds (mul_pos d0 (t.pos i))).exists_gt
  exact ⟨T, t.box.even.over, c, c0, fun S u b le s ab => by
    simpa using h .univ t s .one (by simpa) (fun i _ => ⟨le.trans (l i), by simpa using c0.le.trans (l i)⟩) (by simp)⟩

theorem squares_hull (x : 𝓕.Over X) (z : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ p in squares 𝓕, 𝓕.hullIn (p.1 * X) p.2 Λ < 𝓕.hull X Λ + ε := by
  have : Nonempty {a : Fin 2 → ℝ // ∀ i, 0 < a i} := ⟨1, by simp⟩
  obtain ⟨⟨a, a0⟩, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (𝓕.hull X Λ) e)
  obtain ⟨T, κ, t, h⟩ := exists_isPad (fun _ : Unit => x) a0
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (𝓕.hullAt X a Λ + · * Λ) (by simpa using l)
  exact (eventually_squares_backports t d0).mono fun p l => (l.hullIn_le x z).trans_lt ((h ()).2 Λ z ▸ d)

end RankTwoForms.Bases
