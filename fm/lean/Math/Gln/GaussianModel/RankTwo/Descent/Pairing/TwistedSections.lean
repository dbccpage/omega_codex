import Gln.GaussianModel.RankTwo.Descent.Pairing.Bogomolov

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Yomdin
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X V : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {i : Fin 2} {κ : I → ℝ} {r u z θ D : ℝ}

variable (𝓕) in
structure Extremal (X : ∀ n, Sys (Ω n)) (θ : ℝ) : Prop where
  rational : 𝓕.Rational X
  deg : 𝓕.dot 𝓕.rulings (𝓕.cls X) ≤ 2
  pos : 0 < θ
  small : θ ≤ 1 / 2
  lower : (1 - θ) ^ 2 - θ ^ 2 ≤ 𝓕.hullOver .univ X ((1 - θ) ^ 2)
  upper : 1 - θ ^ 2 ≤ 𝓕.hullOver .univ X ((1 + θ) ^ 2)

theorem exists_under (p : 0 < θ) (l : θ ≤ 1 / 2) : ∃ c ∈ Set.Icc (0 : ℝ) (3 / 2), (c + 1 / 2) * (1 - θ) ^ 2 = 1 - θ ∧
    Volume.Under 2 .univ ![c, 1 / 2] ![(1 - θ) ^ 2, (1 + θ) ^ 2] := by
  obtain ⟨c, d, c0, -, h, a, b, -⟩ := Volume.exists_chord 1 (a := 1 - θ) (b := 1 + θ) (by linarith) (by linarith)
  simp only [Nat.reduceAdd] at a b h
  obtain rfl : d = 1 / 2 := mul_right_cancel₀ p.ne' (by linarith)
  have : (c + 1 / 2) * (1 - θ) = 1 := mul_right_cancel₀ (b := 1 - θ) (by linarith) (by linarith)
  exact ⟨c, ⟨c0, by nlinarith⟩, a, h⟩

theorem Box.exists_axes (v : 𝓕.Box V a) : ∃ F G, 𝓕.Box F (Pi.single 0 (a 0)) ∧ 𝓕.Box G (Pi.single 1 (a 1)) ∧ ∀ᶠ n in 𝓕.𝒰, F n * G n = V n := by
  obtain ⟨F, f, e⟩ := v.exists_factors
  exact ⟨F 0, F 1, (f 0).box (i := 0) (by simp), (f 1).box (i := 1) (by simp), by simpa using e⟩

theorem yomdin_deficit (x : 𝓕.Rational X) (v : 𝓕.Box V (Pi.single i D)) (D0 : 0 < D) (p : ∀ n, 0 < κ n) (r0 : 0 < r) :
    D * (2 / r * 𝓕.hullIn X κ (r ^ 2) - 𝓕.deg X i) ≤ 𝓕.hullIn (X * V) κ (D * (2 * r)) := by
  suffices h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D * (2 / r * 𝓕.hullIn X κ (r ^ 2) - ((𝓕.deg X i + ε) / (1 - ε) + 4 * r * ε)) ≤ 𝓕.hullIn (X * V) κ (D * (2 * r)) by
    simpa using le_of_tendsto (ContinuousAt.tendsto (x := 0) (by fun_prop (disch := simp)) |>.mono_left nhdsWithin_le_nhds) h
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨ε0, ε1⟩
  rw [← sub_pos] at ε1
  obtain ⟨L, hL⟩ := exists_nat_ge (3 / ε + ε)
  obtain ⟨η, η0, small⟩ := Degree.exists_small (b := ε) (fun η => max (η + 3 / ε * (η + η / ε)) (2 * (1 + L) * η)) (by simpa)
  rw [max_lt_iff] at small
  refine le_of_tendsto_of_tendsto ((((tendsto_hullIn x.over p (sq_nonneg r)).const_mul _).sub_const _).const_mul _)
    (tendsto_hullIn (x.over.mul v.even.over) p (by positivity)) ?_
  filter_upwards [x.over, v.even.over, v.even.even i (min (η * ((1 - ε) * r)) η) (by positivity),
    x.over.eventually_tilt_le (i := i) (Λ := L * ((1 - ε) * r)) (by positivity)
      ((x.over.tilt_le_of_nat (x.tilt_le i) (by positivity)).trans_lt (lt_add_of_pos_right _ ε0))] with n x v even tilt
  have u := 𝓕.unit_pos n
  have k := p n
  have := two_hulls (s := {i}) (h := (𝓕.term n).height) (V := fun _ => V n) (D := fun _ => D * 𝓕.unit n) (u := fun _ => (1 - ε) * r * 𝓕.unit n)
    (μ := D * r * κ n) (ν := r ^ 2 * κ n) (ε := ε) (η := η) (L := L) (𝓕.term n).rich (by norm_num; exact ⟨by positivity, ε0, ε1, η0, small.1.le, hL⟩)
    (by simp only [Finset.mem_singleton, forall_eq]
        exact ⟨v, by simpa using even.mono (by grw [min_le_left, mul_assoc]) (min_le_right ..), by positivity, by positivity⟩)
    (by simp) small.2.le x (by positivity) le_rfl (by simp; field_simp) (by positivity)
  rw [mul_assoc (L : ℝ)] at tilt
  simp only [Finset.card_singleton, Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one, zero_mul, zero_add] at this
  grw [tilt, show (1 + 1) * (D * r * κ n) = D * (2 * r) * κ n by ring] at this
  rw [← sub_nonneg] at this ⊢
  refine (mul_nonneg (mul_pos D0 r0).le this).trans_eq ?_
  simp only [Pi.mul_apply, Varieties.const]; field_simp; ring

theorem Rational.le_hullOver (x : 𝓕.Rational X) (i) (r0 : 0 < r) :
    2 / r * 𝓕.hullOver .univ X (r ^ 2) - 𝓕.deg X i ≤ 𝓕.hullOver (.erase .univ i) X (2 * r) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨D, D0, h⟩ := ((eventually_gt_atTop 0).and (eventually_hullOver_le (Λ := 2 * r) (Finset.mem_univ i) x.over (by positivity) (half_pos e))).exists
  obtain ⟨V, v⟩ := 𝓕.exists_axis i D0.le
  suffices D * (2 / r * 𝓕.hullOver .univ X (r ^ 2) - (ε / 2 + 𝓕.deg X i)) ≤ 𝓕.hullOver .univ (X * V) (D * (2 * r)) by
    linarith [le_of_mul_le_mul_left (this.trans (h V v)) D0]
  refine ge_of_tendsto (tendsto_hullOver _ (x.over.mul v.even.over) (by positivity)) ((eventually_width_le_of_mem .univ (half_pos e)).mono fun T w => ?_)
  rw [← mul_assoc]
  refine le_trans ?_ (yomdin_deficit (T.rational.mul x) v D0 (T.unit_pos .univ) r0)
  rw [← degree_cls (T.rational.mul x), cls_mul T.rational x, map_add, degree_cls x, degree_cls T.rational, T.even.deg_eq]
  grw [← T.hullOver_le _ x.over (sq_nonneg r), w i (Finset.mem_univ _)]

theorem Rational.sum_le_hullOver {α : Type} {J : Finset α} {c L : α → ℝ} (x : 𝓕.Rational X) (i) (under : Volume.Under 2 J c L) (top : ∀ j ∈ J, L j ≤ 4) :
    ∑ j ∈ J, c j * 𝓕.hullOver .univ X (L j) ≤ (𝓕.hullOver (.erase .univ i) X 4 + 𝓕.degree i (𝓕.cls X)) / 2 := by
  let G Y := (𝓕.hullOver (.erase .univ i) Y 4 + 𝓕.degree i (𝓕.cls Y)) / 2
  have p := under.nonneg
  have layer (u) (u0 : 0 ≤ u) (u4 : u ≤ 4) : ∃ C ≥ 0, ∀ Y, 𝓕.Rational Y → ∑ j ∈ J, c j * min u (L j) ≤ G Y + C * (u - 𝓕.hullOver .univ Y u) := by
    obtain ⟨r, r0, rfl⟩ : ∃ r ≥ 0, r ^ 2 = u := ⟨√u, by positivity, Real.sq_sqrt u0⟩
    refine ⟨r⁻¹, by positivity, fun Y y => (under.le r r0).trans ?_⟩
    simp only [G, degree_cls y]
    obtain rfl | r0 := r0.eq_or_lt
    · have := hullOver_nonneg (s := .erase .univ i) (Λ := 4) y.over (by simp); have := 𝓕.deg_nonneg Y i
      simp; positivity
    have e : r⁻¹ * r ^ 2 = r := by field_simp
    linear_combination 1 / 2 * (y.le_hullOver i r0).trans (hullOver_mono (Λ' := 4) y.over (by positivity) (by nlinarith)) - e
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨N, N0, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_mul (∑ j ∈ J, c j)).eventually_le_const
    (u := ε) (by simpa))).exists
  suffices h : ∀ μ ≥ 0, (∑ j ∈ J, c j) * μ ≤ ε → ∀ (N : ℕ) u, 0 ≤ u → u + N * μ = 4 → ∃ C ≥ 0, ∀ Y, 𝓕.Rational Y →
      ∑ j ∈ J, c j * 𝓕.hullOver .univ Y (L j) ≤ G Y + ε + C * (u - 𝓕.hullOver .univ Y u) by
    obtain ⟨C, -, h⟩ := h _ (by positivity) small N 0 le_rfl (by field_simp; simp)
    simpa [hullOver_zero x.over] using h X x
  intro μ μ0 small N
  induction N with (intro u u0 eq; obtain ⟨C, c0, h⟩ := layer u u0 (eq ▸ le_add_of_nonneg_right (by positivity)); refine ⟨C, c0, fun Y y => ?_⟩)
  | zero =>
    obtain rfl : u = 4 := by simpa using eq
    have : ∑ j ∈ J, c j * 𝓕.hullOver .univ Y (L j) ≤ ∑ j ∈ J, c j * min 4 (L j) := Finset.sum_le_sum fun j m =>
      mul_le_mul_of_nonneg_left ((price_hullOver_le_of_nonneg y.over (p j m).2).trans (by simpa using top j m)) (p j m).1
    linarith [h Y y]
  | succ N next =>
    have l : 0 ≤ u + μ := by positivity
    obtain ⟨D, d0, next⟩ := next (u + μ) l (by push_cast at eq; linarith)
    refine le_of_forall_pos_le_add fun ε' e' => ?_
    obtain ⟨ζ, z, tiny⟩ := exists_pos_mul_lt e' (∑ j ∈ J, c j + D + 1)
    obtain ⟨T, thin, near, near'⟩ := ((eventually_cls_le_smul_rulings z).and (((tendsto_hullOver .univ y.over l).eventually_le_const (lt_add_of_pos_right _ z)).and
      ((tendsto_hullOver_mul (s := .erase .univ i) (Λ := 4) (Z := Pad.sys) (f := 𝓕.late .univ) y.over (.of_forall Pad.rational) (fun j _ => by
        simpa [(Pad.even _).deg_eq] using tendsto_width_free (𝓕 := 𝓕) (Finset.mem_univ j)) (by simp)).eventually_le_const (lt_add_of_pos_right _ z)))).exists
    obtain ⟨K, σ, k⟩ := T.exists_minimises .univ y.over l
    obtain ⟨Q, ⟨s0, s1⟩, rk, rq, -, -, cl, hulls⟩ := (T.rational.mul y).exists_quot k.isSub k.share
    have s2 := sub_nonneg.2 s1
    have weigh {σ a b : ℝ} (p : 0 ≤ σ) (h : 0 < σ → a ≤ b) : σ * a ≤ σ * b := by
      obtain rfl | q := p.eq_or_lt; exacts [by simp, mul_le_mul_of_nonneg_left (h q) p]
    have full := (k.deficit_le y.over l).trans (sub_le_iff_le_add'.2 near)
    have split : ∑ j ∈ J, c j * 𝓕.hullOver .univ Y (L j) ≤ σ * ∑ j ∈ J, c j * 𝓕.hullOver .univ K (L j) + (1 - σ) * ∑ j ∈ J, c j * min u (L j) +
        ((1 - σ) * μ + ζ) * ∑ j ∈ J, c j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j m => ?_
      suffices h : 𝓕.hullOver .univ Y (L j) ≤ σ * 𝓕.hullOver .univ K (L j) + (1 - σ) * (min u (L j) + μ) + ζ by linarith [mul_le_mul_of_nonneg_left h (p j m).1]
      obtain o | o := le_total u (L j)
      · rw [min_eq_left o]; linarith [k.deficit_add_le y.over l (p j m).2]
      rw [min_eq_right o]
      linarith [price_hullOver_le_of_nonneg (s := .univ) y.over (p j m).2, mul_nonneg s2 μ0,
        weigh s0 fun q => hullOver_le_add (s := .univ) (Λ' := u + μ) (rk q).over (p j m).2 (by linarith)]
    rw [cls_mul T.rational y] at cl
    have deg := degree_mono i (cl.trans (add_le_add_left thin _))
    simp only [map_add, map_smul, smul_eq_mul, degree_rulings_eq] at deg
    have def' := (hulls .univ u u0).1.trans (sub_le_sub_left (mul_comm Y _ ▸ hullOver_le_mul y.over T.over u0) _)
    rw [mul_comm] at near'
    have a := weigh s0 fun q => next K (rk q)
    have b := weigh s2 fun q => h Q (rq (sub_pos.1 q))
    simp only [G] at a b ⊢
    linear_combination split + a + b + 1 / 2 * (deg + (hulls (.erase .univ i) 4 (by simp)).2 + near') + mul_le_mul_of_nonneg_left small s2 + D * full + C * def' + tiny.le

theorem Extremal.le_hull_box (x : 𝓕.Extremal X θ) (v : 𝓕.Box V fun _ => z) (z0 : 0 ≤ z) :
    (1 + z) ^ 2 - (1 + 10 * z) * θ ^ 2 ≤ 𝓕.hull (X * V) ((4 + z) ^ 2) := by
  obtain ⟨x, d, p, l, lower, upper⟩ := x
  obtain ⟨c, ⟨c0, c1⟩, chord, under⟩ := exists_under p l
  have one (i) : 2 - 5 * θ ^ 2 ≤ 𝓕.hullOver (.erase .univ i) X 4 + 𝓕.degree i (𝓕.cls X) := by
    have := x.sum_le_hullOver i under (by simp; constructor <;> nlinarith)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linear_combination 2 * (this + c * lower + 1 / 2 * upper - chord + θ ^ 2 * c1)
  rw [dot_rulings] at d
  obtain ⟨F, G, f, g, eq⟩ := v.exists_axes
  have a := newton (Λ := 16) (Λ' := 4) (Finset.mem_univ 0) x.over f (by simp) (by simp)
  have b := newton (Λ := 4) (Λ' := 1) (s := .erase .univ 1) (by simp) x.over f (by simp) (by simp)
  have c := newton (Λ := 16 + z * 4) (Λ' := 4 + z * 1) (Finset.mem_univ 1) (x.over.mul f.even.over) g (by positivity) (by positivity)
  rw [show (Finset.univ.erase (1 : Fin 2)).erase 0 = ∅ by decide, hullOver_empty x zero_le_one, min_self] at b
  rw [hullOver_congr (Y := X * V) (X := X * F * G) (eq.mono fun n e => by simp [mul_assoc, e]), hullOver_univ (x.over.mul v.even.over) (by positivity),
    show 16 + z * 4 + z * (4 + z * 1) = (4 + z) ^ 2 by ring] at c
  linear_combination a + z * b + c + z * (one 0 + one 1 + d) + upper.trans (hullOver_mono (Λ' := 16) x.over (sq_nonneg _) (by nlinarith))

end Maass.Varieties
