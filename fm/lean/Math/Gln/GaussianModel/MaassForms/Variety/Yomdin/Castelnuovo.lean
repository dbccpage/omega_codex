import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Family

namespace Maass.Yomdin
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Varieties Degree
noncomputable section

theorem increment_incl {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {K X : Sys Ω} {ε Λ : ℝ} (i : Sys.Incl k ε K X) (r : k.Rich)
    (y : K.Over k F) (x : X.Over k F) (l : 0 ≤ Λ) : (1 - 2 * ε) * (K.hull k (2 * Λ) - K.hull k Λ) ≤ X.hull k (2 * Λ) - X.hull k Λ + 3 * ε * Λ := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, le, d, s⟩ := i
  have l' : 0 ≤ 2 * Λ := by positivity
  have y' := y.mul (Sys.over_const q z)
  rw [← Sys.hull_mul_const r y.1 (Sys.over_const q z) l, ← Sys.hull_mul_const r y.1 (Sys.over_const q z) l']
  rw [← e] at y' ⊢
  have n := (Sys.over_sys.1 y').1
  have a := unnormalisedHull_sub_le_of_le n (Sys.over_sys.1 x).1 l (show Λ ≤ 2 * Λ by linarith) le A'
  have b := (abs_le.1 (abs_unnormalisedHull_sub_le_inf n l A A')).1
  have c := (abs_le.1 (abs_unnormalisedHull_sub_le_inf n l' A A')).2
  simp only [← Sys.raw_sys_eq_unnormalisedHull N A, ← Sys.raw_sys_eq_unnormalisedHull N' A', y'.raw_eq_rank_mul_hull, x.raw_eq_rank_mul_hull, Sys.rank_sys] at a b c d s
  have f : (1 - 2 * ε) * exc N' A' ≤ exc N A := by
    linarith [Hulls.exc_sup_eq_sub_of_le le A', sup_comm N A' ▸ s, Hulls.excess_le_add_inf₂ N A' A, Hulls.dist_inf_eq N A A', exc_nonneg (N ⊓ A') A]
  have g : 0 ≤ (sys N A).hull k (2 * Λ) - (sys N A).hull k Λ := sub_nonneg.2 (Sys.hull_mono l (by linarith))
  refine le_of_mul_le_mul_left ?_ (Sys.over_sys.1 x).2.2
  linear_combination a + b + c + 3 * Λ * d + mul_le_mul_of_nonneg_right f g

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X K : ∀ n, Sys (Ω n)} {V : ∀ n, ι → Sys (Ω n)} {t : I → ι → ℝ} {a b : ι → ℝ} {κ : I → ℝ} {c σ Λ Λ' : ℝ} {s : Finset ι}

structure Boxes (𝓕 : Varieties Ω ι) (V : ∀ n, ι → Sys (Ω n)) (t : I → ι → ℝ) : Prop where
  pos (n i) : 0 < t n i
  box : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε

theorem Boxes.axes (v : Boxes 𝓕 V t) (s) : Axes 𝓕 s V t := .of_box (fun n i _ => v.pos n i) v.box

theorem exists_boxes {f : ∀ n, (ι → Sys (Ω n)) → (ι → ℝ) → ℝ} (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (V : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧
    Height.IsBox (𝓕.term n).height V (fun i => t i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧ f n V t ≤ ε) :
    ∃ V t, Boxes 𝓕 V t ∧ ∀ ⦃c⦄, Tendsto (fun n => f n (V n) (t n)) 𝓕.𝒰 (𝓝 c) → c ≤ 0 := by
  obtain ⟨δ, -, z, h⟩ := exists_slow_pos h
  have : Nonempty {t : ι → ℝ // ∀ i, 0 < t i} := ⟨1, by simp⟩
  obtain ⟨V, h⟩ := Filter.skolem.1 h
  obtain ⟨t, h⟩ := Filter.skolem.1 (h.mono fun _ h => Subtype.exists'.1 (h.imp fun _ => exists_prop.2))
  refine ⟨V, (t ·), ⟨fun n => (t n).2, fun ε e => ?_⟩, fun c l => le_of_tendsto_of_tendsto l z (h.mono fun _ h => h.2)⟩
  filter_upwards [h, z.eventually_le_const e] with n h l using h.1.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l

theorem Boxes.tilt_sub (v : Boxes 𝓕 V t) (x : 𝓕.Even X a) {i} (m : i ∉ s) (σ0 : 0 < σ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n * ∏ j ∈ s, V n j) ∧ σ * (X n * ∏ j ∈ s, V n j).rank ≤ (K n).rank) (Λ : ℕ) : 𝓕.tilt K i Λ ≤ a i := by
  have o s := (v.axes s).mul x.over
  have even : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Even (X n * ∏ j ∈ s, V n j) (a i * 𝓕.unit n) (ε * 𝓕.unit n) ε := by
    clear k
    induction s using Finset.cons_induction with
    | empty => simpa using x.even i
    | cons j s nj ih =>
      intro ε e
      have p : 0 < min (ε / 4) 1 := by positivity
      have l := min_le_left (ε / 4) 1
      filter_upwards [ih (by simp_all) _ p, v.box _ p, o s] with n a b o
      rw [prod_cons, mul_comm (V n j), ← mul_assoc, ← add_zero (_ * 𝓕.unit n)]
      exact (a.mul (b.other (by simp_all)) o (b.over j) (min_le_right ..)).mono (by nlinarith [𝓕.unit_pos n]) (by linarith)
  refine le_of_small (fun ε => a i + (1 + |a i| + Λ) * ε / σ) fun ε e => ((o s).of_share σ0 k).tilt_le Λ.cast_nonneg ?_
  filter_upwards [k, even ε e, o s] with n k even o
  have u := 𝓕.unit_pos n
  have h := (even.block o).tilt_sub (Λ := Λ * 𝓕.unit n) k.1 (by positivity)
  grw [abs_mul, abs_of_pos u, (le_div_iff₀' σ0).2 k.2] at h
  exact le_of_mul_le_mul_left (by linear_combination h) ((mul_pos σ0 o.pos).trans_le k.2)

variable [∀ n, Complete (Ω n)]

theorem hullIn_div (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c) (l : 0 ≤ Λ) : 𝓕.hullIn X (fun n => κ n / c) Λ = c * 𝓕.hullIn X κ (Λ / c) :=
  𝓕.lim_eq (((tendsto_hullIn x p (div_nonneg l c0.le)).const_mul c).congr fun n => by field_simp)

def Flat (𝓕 : Varieties Ω ι) (X : ∀ n, Sys (Ω n)) (κ : I → ℝ) : Prop := 𝓕.hullIn X κ 2 - 𝓕.hullIn X κ 1 ≤ 0

theorem tendsto_increment (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) :
    Tendsto (fun n => ((X n).hull (𝓕.const n) (2 * κ n) - (X n).hull (𝓕.const n) (κ n)) / κ n) 𝓕.𝒰 (𝓝 (𝓕.hullIn X κ 2 - 𝓕.hullIn X κ 1)) := by
  simpa [sub_div] using (tendsto_hullIn x p zero_le_two).sub (tendsto_hullIn x p zero_le_one)

theorem absorbed_iff (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) :
    𝓕.Absorbed X κ ↔ ∃ V t, Boxes 𝓕 V t ∧ Flat 𝓕 (fun n => X n * ∏ i, V n i) fun n => κ n * ∏ i, t n i := by
  refine ⟨fun h => ?_, fun ⟨V, t, v, f⟩ ε e => ?_⟩
  · obtain ⟨V, t, v, f⟩ := exists_boxes (𝓕 := 𝓕) fun ε e => (h ε e).mono fun n => Exists₂.imp fun V t h =>
      ⟨h.1, h.2.1, (div_le_iff₀ (mul_pos (p n) (prod_pos fun i _ => h.1 i))).2 (sub_le_iff_le_add'.2 h.2.2)⟩
    exact ⟨V, t, v, f (tendsto_increment ((v.axes _).mul x) ((v.axes _).unit p))⟩
  · have u := (v.axes univ).unit p
    filter_upwards [v.box ε e, (tendsto_increment ((v.axes _).mul x) u).eventually_le_const (f.trans_lt e)] with n b l
    exact ⟨V n, t n, v.pos n, b, sub_le_iff_le_add'.1 ((div_le_iff₀ (u n)).1 l)⟩

namespace Flat

theorem le_one (f : Flat 𝓕 X κ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn X κ Λ ≤ 1 := by
  refine (le_of_tendsto_of_tendsto (tendsto_hullIn x p l) (((tendsto_increment x p).const_mul (Λ + 1)).const_add 1) ?_).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) f))
  filter_upwards [x] with n x
  have p := p n
  have c := ((X n).concaveOn_hull (𝓕.const n)).2
  replace c := c (x := κ n) (y := (Λ + 2) * κ n) p.le (Set.mem_Ici.2 (by positivity)) (a := Λ / (Λ + 1)) (b := 1 / (Λ + 1))
    (by positivity) (by positivity) (by field_simp)
  simp only [smul_eq_mul, show Λ / (Λ + 1) * κ n + 1 / (Λ + 1) * ((Λ + 2) * κ n) = 2 * κ n by field_simp; ring] at c
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)] at c
  have m : (X n).hull (𝓕.const n) (Λ * κ n) ≤ (X n).hull (𝓕.const n) ((Λ + 2) * κ n) := by gcongr; simp
  linear_combination (c + m + x.hull_le p.le) / κ n + div_self p.ne'

theorem sub (f : Flat 𝓕 X κ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (σ0 : 0 < σ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) : Flat 𝓕 K κ := by
  refine nonpos_of_mul_nonpos_right (le_trans (le_of_tendsto_of_tendsto ((tendsto_increment (x.of_share σ0 k) p).const_mul σ) (tendsto_increment x p) ?_) f) σ0
  filter_upwards [x, k, x.of_share σ0 k] with n x k y
  have p := p n
  have a := k.1.unnormalisedHull_sub_le x.1 p.le (show _ ≤ 2 * κ n by linarith)
  simp only [x.raw_eq_rank_mul_hull, y.raw_eq_rank_mul_hull] at a
  refine le_of_mul_le_mul_left ?_ x.pos
  linear_combination (a + mul_le_mul_of_nonneg_right k.2 (sub_nonneg.2 (Sys.hull_mono (X := K n) (k := 𝓕.const n) p.le (show _ ≤ 2 * κ n by linarith)))) / κ n

theorem sub_mul {M : ∀ n, Sys (Ω n)} (f : Flat 𝓕 (fun n => X n * M n) κ) (x : 𝓕.Over X) (m : 𝓕.Over M) (p : ∀ n, 0 < κ n) (σ0 : 0 < σ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) : Flat 𝓕 (fun n => K n * M n) κ :=
  f.sub (x.mul m) p σ0 ((k.and m).mono fun _ ⟨k, m⟩ => ⟨k.1.mul_right m.1, by simpa [← mul_assoc] using mul_le_mul_of_nonneg_right k.2 m.pos.le⟩)

theorem incl (f : Flat 𝓕 X κ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (k : 𝓕.Over K) (i : 𝓕.Incl K X) : Flat 𝓕 K κ := by
  refine le_of_small (fun ε => ε * (3 + 2 * (𝓕.hullIn K κ 2 - 𝓕.hullIn K κ 1))) fun ε e => ?_
  have := le_of_tendsto_of_tendsto ((tendsto_increment k p).const_mul (1 - 2 * ε)) ((tendsto_increment x p).add_const (3 * ε)) (by
    filter_upwards [x, k, i ε e] with n x k i
    have p := p n
    linear_combination increment_incl i (𝓕.term n).rich k x p.le / κ n + 3 * ε * div_self p.ne')
  unfold Flat at f; linarith

theorem castelnuovo (f : Flat 𝓕 (fun n => X n * ∏ i ∈ s, V n i) fun n => κ n * ∏ i ∈ s, t n i) (v : Axes 𝓕 s V t) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n)
    (full : 𝓕.hullIn X κ c = c) (d : ∀ i ∈ s, ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ b i) : c ≤ ∏ i ∈ s, b i := by
  obtain c0 | c0 := le_or_gt c 0
  · exact c0.trans (prod_nonneg fun i m => nonneg_of_tilt_le (d i m))
  refine le_of_small (fun ε => ∏ i ∈ s, (b i + ε)) fun ε e => ?_
  have b0 i m : 0 < b i + ε := add_pos_of_nonneg_of_pos (nonneg_of_tilt_le (d i m)) e
  have q := prod_pos b0
  have := v.yomdin x p c0 full b0 (fun i m Λ => by linarith [d i m Λ]) le_rfl
  simp only [prod_div_distrib, ← mul_div_assoc, zero_mul] at this
  grw [hullIn_div (v.mul x) (v.unit p) q (by positivity), f.le_one (v.mul x) (v.unit p) (by positivity)] at this
  simpa using this

theorem hullIn_le (f : Flat 𝓕 (fun n => X n * ∏ i ∈ s, V n i) fun n => κ n * ∏ i ∈ s, t n i) (v : Axes 𝓕 s V t) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n)
    (σ0 : 0 < σ) (d : ∀ K : ∀ n, Sys (Ω n), (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) →
      ∀ i ∈ s, ∀ Λ : ℕ, 𝓕.tilt K i Λ ≤ b i) (l0 : 0 ≤ Λ) (l : ∏ i ∈ s, b i ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hullIn X κ Λ' ≤ 𝓕.hullIn X κ Λ + σ * (Λ' - Λ) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨K, k⟩ := Filter.skolem.1 (Eventually.mono x fun n x => Sys.exists_minimiser (Λ := (Λ + ε) * κ n) x.1 (by have := p n; positivity))
  obtain h | h := 𝓕.𝒰.em fun n => σ * (X n).rank ≤ (K n).rank
  · have sub := (k.mono fun _ h => h.1).and h
    have y := x.of_share σ0 sub
    have := (f.sub_mul x v.prod (v.unit p) σ0 sub).castelnuovo (c := Λ + ε) v y p ((𝓕.lim_congr (by
      filter_upwards [k, y] with n k y
      have := p n; have := y.pos
      rw [Sys.hull_eq_div, k.2.2.1 _ (by positivity) le_rfl]; field_simp)).trans (𝓕.lim_const _)) (d K sub)
    linarith
  refine le_of_tendsto_of_tendsto (tendsto_hullIn x p (l0.trans l')) (((tendsto_hullIn x p l0).add_const _).add_const _) ?_
  filter_upwards [x, k, h] with n x k h
  have p := p n; have r := x.pos
  have a := k.2.2.2 _ (mul_nonneg (l0.trans l') p.le)
  have b := x.hull_le_add (mul_nonneg l0 p.le) (show _ ≤ (Λ + ε) * κ n by nlinarith)
  simp only [x.raw_eq_rank_mul_hull] at a
  have c : (X n).hull (𝓕.const n) (Λ' * κ n) ≤ (X n).hull (𝓕.const n) (Λ * κ n) + (σ * (Λ' - Λ) + ε) * κ n := le_of_mul_le_mul_left (by
    linear_combination a + (X n).rank * b + κ n * mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.2 l') + ε * κ n * (K n).rank_nonneg) r
  linear_combination c / κ n + (σ * (Λ' - Λ) + ε) * div_self p.ne'

end Flat

theorem hullIn_eq (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') (h : ∀ σ > 0, 𝓕.hullIn X κ Λ' ≤ 𝓕.hullIn X κ Λ + σ * (Λ' - Λ)) :
    𝓕.hullIn X κ Λ' = 𝓕.hullIn X κ Λ :=
  (le_of_small _ h).antisymm (hullIn_mono x p l l')

end
end Maass.Yomdin
