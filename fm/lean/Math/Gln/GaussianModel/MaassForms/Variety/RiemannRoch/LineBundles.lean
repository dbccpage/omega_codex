import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.SurfaceIntersections
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic
import Gln.GaussianModel.MaassForms.Variety.Cut.Basic
import Gln.GaussianModel.MaassForms.Variety.Degree.EvenSystems

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Filter Topology Real
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y V F M P : ∀ n, Sys (Ω n)} {ε Λ : ℝ}

variable (𝓕) in
def HasRoots (P : ∀ n, Sys (Ω n)) (a : ι → ℝ) : Prop := ∀ l : ℕ, 0 < l → ∃ V E, 𝓕.Even V ((l : ℝ)⁻¹ • a) ∧ 𝓕.Even E 0 ∧ P = V ^ l * E

theorem HasRoots.even {a} (h : HasRoots 𝓕 P a) : 𝓕.Even P a := by
  obtain ⟨V, E, v, e, rfl⟩ := h 1 one_pos
  simpa using v.mul e

theorem HasRoots.one : HasRoots 𝓕 1 0 := fun _ _ => ⟨1, 1, by simpa using Box.one.even, Box.one.even, by simp⟩

theorem HasRoots.mul {a b} (x : HasRoots 𝓕 X a) (y : HasRoots 𝓕 Y b) : HasRoots 𝓕 (X * Y) (a + b) := fun l l0 => by
  obtain ⟨V, E, v, e, rfl⟩ := x l l0
  obtain ⟨W, F, w, f, rfl⟩ := y l l0
  exact ⟨V * W, E * F, by simpa using v.mul w, by simpa using e.mul f, by rw [mul_pow]; ac_rfl⟩

theorem HasRoots.prod {α : Type*} {X : α → ∀ n, Sys (Ω n)} {a : α → ι → ℝ} (h : ∀ j, HasRoots 𝓕 (X j) (a j)) (s : Finset α) :
    HasRoots 𝓕 (∏ j ∈ s, X j) (∑ j ∈ s, a j) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons j s _ p => simpa only [Finset.prod_cons, Finset.sum_cons] using (h j).mul p

theorem HasRoots.pow {a} (x : HasRoots 𝓕 X a) (m : ℕ) : HasRoots 𝓕 (X ^ m) (m • a) := by simpa using HasRoots.prod (fun _ => x) (.range m)

omit [∀ n, Complete (Ω n)] in
theorem hasRoots_of_ray {u : I → ℝ} {k : I → ℕ} {a : ι → ℝ} {s : ℝ} (top : Tendsto u 𝓕.𝒰 atTop)
    (h : ∀ (m : I → ℕ) (t : ℝ), Tendsto (fun n => m n / u n) 𝓕.𝒰 (𝓝 t) → 𝓕.Even (fun n => X n ^ m n) (t • a))
    (t : Tendsto (fun n => k n / u n) 𝓕.𝒰 (𝓝 s)) : HasRoots 𝓕 (fun n => X n ^ k n) (s • a) := fun l l0 => by
  have r : Tendsto (fun n => (k n % l : ℕ) / u n) 𝓕.𝒰 (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := l) (by simp) (.of_forall fun n => mod_cast (Nat.mod_lt _ l0).le) top
  rw [smul_smul]
  refine ⟨_, _, h (fun n => k n / l) _ ?_, by simpa using h _ _ r, funext fun n => by simp [← pow_mul, ← pow_add, Nat.div_add_mod']⟩
  convert (t.sub r).const_mul (l : ℝ)⁻¹ using 2 with n
  · have : ((k n / l : ℕ) * l + (k n % l : ℕ) : ℝ) = k n := mod_cast Nat.div_add_mod' ..
    rw [← sub_div, ← eq_sub_of_add_eq this]; field_simp
  · simp

theorem slow_roots (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, HasRoots (𝓕.scale k) (fun n => X n ^ k n) (𝓕.deg X) := by
  filter_upwards [x.slow_ray, slow_tendsto, slow_pos] with k h t p
  simpa using hasRoots_of_ray (𝓕 := 𝓕.scale k) (k := k) (s := 1) (tendsto_natCast_atTop_atTop.comp t) h (by simp [(p _).ne'])

theorem even_slow_diagonal {X : ℕ → ∀ n, Sys (Ω n)} {a} (h : ∀ᶠ m in atTop, 𝓕.Even (X m) a) : ∀ᶠ k in 𝓕.slow, 𝓕.Even (fun n => X (k n) n) a := by
  filter_upwards [slow_of_eventually (h.mono fun _ h => h.over), eventually_countable_forall.2 fun p : ι × ℕ =>
    slow_of_eventually (h.mono fun _ h => h.even p.1 (1 / (p.2 + 1)) (by positivity))] with k o e
  refine ⟨o, fun i ε ε0 => ?_⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt ε0
  exact (e (i, j)).mono fun n h => h.mono (mul_le_mul_of_nonneg_right l.le (𝓕.unit_pos n).le) l.le

theorem exists_hasRoots (𝓕 : Varieties Ω ι) {a : ι → ℝ} (p : ∀ i, 0 ≤ a i) : ∃ F, HasRoots 𝓕 F a := by
  choose W w using fun m : ℕ => exists_box 𝓕 (a := (m.factorial : ℝ)⁻¹ • a) fun i => mul_nonneg (by positivity) (p i)
  have (l : ℕ+) := even_slow_diagonal (𝓕 := 𝓕) (X := fun m => W m ^ (m.factorial / l)) (a := (l : ℝ)⁻¹ • a) <|
    (eventually_ge_atTop (l : ℕ)).mono fun m h => by
      convert (w m).even.pow _ using 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_div_charZero (Nat.dvd_factorial l.pos h)]
      congr 1; field_simp
  obtain ⟨k, h, t⟩ := ((eventually_countable_forall.2 this).and slow_tendsto).exists
  refine ⟨fun n => W (k n) n ^ (k n).factorial, fun l l0 => ⟨_, fun n => W (k n) n ^ ((k n).factorial % l), h ⟨l, l0⟩, Box.one.even.congr ?_,
    funext fun n => by simp [← pow_mul, ← pow_add, Nat.div_add_mod']⟩⟩
  filter_upwards [t.eventually_ge_atTop l] with n h
  simp [Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial l0 h)]

variable (𝓕) in
structure IsLine (P : ∀ n, Sys (Ω n)) : Prop where
  roots : HasRoots 𝓕 P (𝓕.deg P)
  hull {Λ : ℝ} : 0 ≤ Λ → 𝓕.hull P Λ = min (𝓕.vol (𝓕.cls P)) Λ

theorem IsLine.rational (h : IsLine 𝓕 P) : 𝓕.Rational P := h.roots.even.rational

theorem HasRoots.isLine {a} (r : HasRoots 𝓕 P a) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hull P Λ = min (𝓕.vol (𝓕.cls P)) Λ) : IsLine 𝓕 P := ⟨r.even.deg_eq ▸ r, h _⟩

theorem HasRoots.exists_cut {a} {θ : ℝ} (roots : HasRoots 𝓕 P a) (θ0 : 0 < θ) : ∃ (T U V Z j τ : _) (r : ℕ), 𝓕.Rational T ∧ 𝓕.Rational U ∧
    (∀ i, 𝓕.deg T i ≤ θ ∧ 𝓕.deg U i ≤ θ) ∧ 𝓕.Rational V ∧ 𝓕.Over Z ∧ V ^ r * U = P * Z ∧ 𝓕.Timed V j τ ∧ r < τ ∧ τ / (τ - r) ^ 2 ≤ θ ∧
      𝓕.HasCut V j ((1 - θ) * exp (-τ)) (T * P) := by
  obtain ⟨α, α0, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  have small (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const θ0
  obtain ⟨s, s0, h₁, h₂, h₃⟩ := ((eventually_gt_atTop 0).and <| (small α).and <| (small (cutConst (Fintype.card ι) * (α / θ) ^ 2)).and (small 1)).exists
  obtain ⟨r, sum⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right s0 (show 2 ≤ 3 by simp))
  obtain ⟨V, E, v, e, rfl⟩ := roots (s ^ 3) (by positivity)
  obtain ⟨Z, z, thin⟩ := exists_thin 𝓕
  have w := v.mul z
  obtain ⟨j, time⟩ := exists_timed w.over (thin V) (s ^ 3).cast_nonneg
  obtain ⟨T, κ, t, o⟩ := exists_isPad (a := fun _ => θ) w.over.pow fun _ => θ0
  have cube := Nat.le_self_pow three_ne_zero s
  have c := (t.hasCut (α := α / (s ^ 3 : ℕ)) time w (fun r => (o r).1)
    (fun i => by simp only [Pi.smul_apply, add_zero, smul_eq_mul, inv_mul_eq_div]; gcongr; exact le i) (le_trans (by gcongr) h₁)).mul_right e.over
  have t := t.box.even.mul (z.pow (s ^ 3))
  have u := (v.pow (s ^ 2)).mul e
  refine ⟨_, _, _, _, j, _, r, t.rational, u.rational, fun i => ⟨by simp [t.deg_eq], ?_⟩, w.rational, z.over.pow r,
    by rw [sum, pow_add, mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc], time, by rw [Nat.cast_lt, sum]; simp [s0], ?_, ?_⟩
  · grw [← h₁, ← le i]
    exact le_of_eq (by simp [u.deg_eq]; field_simp)
  · rw [show ((s ^ 3 : ℕ) - r : ℝ) = s ^ 2 by simp [sum]]
    exact le_trans (le_of_eq (by push_cast; field_simp)) h₃
  rw [Nat.floor_natCast, mul_pow, mul_comm (V ^ _), ← mul_assoc, mul_assoc _ (V ^ _)] at c
  refine c.mono ?_
  gcongr
  exact le_trans (le_of_eq (by field_simp)) ((div_le_div_of_nonneg_left (mul_nonneg (cutConst_nonneg _) (sq_nonneg _)) (by positivity) (Nat.cast_le.2 cube)).trans h₂)

theorem isLine [Nonempty ι] (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, IsLine (𝓕.scale k) fun n => X n ^ k n := by
  filter_upwards [slow_roots x, hull_slow x, up_cls x, volume_up (𝓕 := 𝓕) (.cls X)] with k roots h up v
  exact roots.isLine fun _ l => by rw [h _ l, ← v, up, volume_eq_vol (.cls _)]

theorem hull_le_of_covers (h : ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (X n) (Y n)) (x : 𝓕.Over X) (y : 𝓕.Over Y) (m : 𝓕.Over M) (l : 0 ≤ Λ) :
    𝓕.hull (Y * M) Λ ≤ 𝓕.hull (X * M) Λ + ε * Λ := by
  classical
  rw [← hullOver_univ (y.mul m) l, ← hullOver_univ (x.mul m) l]
  refine le_of_tendsto_of_tendsto' (tendsto_hullOver _ (y.mul m) l) ((tendsto_hullOver _ (x.mul m) l).add_const _) fun T =>
    le_of_tendsto_of_tendsto (tendsto_hullIn (T.over.mul (y.mul m)) (T.unit_pos _) l) ((tendsto_hullIn (T.over.mul (x.mul m)) (T.unit_pos _) l).add_const _) ?_
  filter_upwards [h, T.over.mul m] with n h o
  have p := T.unit_pos .univ n
  simp only [Pi.mul_apply, mul_left_comm (T.sys n)]
  rw [div_add' _ _ _ p.ne', mul_assoc ε]
  exact div_le_div_of_nonneg_right (h _ o.top _ (by positivity)) p.le

theorem hull_le_axis [DecidableEq ι] {i : ι} {a b : ℝ} (v : 𝓕.Even V (Pi.single i a)) (f : HasRoots 𝓕 F (Pi.single i b)) (le : b ≤ a)
    (m : 𝓕.Over M) (l : 0 ≤ Λ) : 𝓕.hull (F * M) Λ ≤ 𝓕.hull (V * M) Λ := by
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt η0 (1 + Λ)
  obtain ⟨δ, δ0, near⟩ := hull_mul_le (v.over.mul m) l ε0
  obtain ⟨c, c0, short⟩ := exists_pos_mul_lt δ0 b
  obtain ⟨r, r0, big⟩ := ((eventually_gt_atTop 0).and <| (tendsto_const_div_atTop_nhds_zero_nat ((1 + c) / c ^ 2)).eventually_lt_const ε0).exists
  obtain ⟨W, E, w, e, rfl⟩ := f r r0
  rw [← Pi.single_smul, smul_eq_mul] at w
  obtain ⟨Z, z, thin⟩ := exists_thin 𝓕
  have u := w.mul z
  rw [add_zero] at u
  obtain ⟨j, time⟩ := exists_timed (τ := r + c * r) u.over (thin W) (by positivity)
  obtain ⟨T, width, o⟩ := exists_pad (a := fun _ => δ) (fun r => v.over.mul (u.over.pow r)) fun _ => δ0
  have pad := T.isPad_mul (v.box (i := i) fun _ n => by simp [n]) (by simpa using o 0)
  obtain ⟨σ, C, s, cut⟩ := pad.hasCut_exact time u (by simpa only [mul_assoc] using o) (by simp only [width, Pi.add_apply, Pi.single_eq_same]; field_simp; linarith)
  obtain rfl := s.antisymm (cut.share_le time)
  have k := cut.over_left (exp_pos _)
  have h₁ := hull_le_of_covers (Y := C * (W * Z) ^ r) (cut.covers (m := r) (ε := ε) time (exp_pos _) (lt_add_of_pos_right _ (by positivity))
    (lt_of_eq_of_lt (by rw [← exp_add, neg_add_cancel, exp_zero, sub_self, zero_add, add_sub_cancel_left]; field_simp) big)) cut.over (k.mul (u.over.pow r)) m l
  have h₂ := near T.sys T.rational (by simp [T.even.deg_eq, width])
  have y := (w.over.pow r).mul m
  have h₃ := (covers_mul y (k.mul (z.over.pow r))).hull_le (y.mul (k.mul (z.over.pow r))) y l
  rw [mul_right_comm, ← hullOver_univ (y.mul e.over) l, hullOver_mul_eq y e.rational (by simp [e.deg_eq]) l, hullOver_univ y l]
  rw [show C * (W * Z) ^ r * M = W ^ r * M * (C * Z ^ r) by rw [mul_pow]; ac_rfl, mul_rotate T.sys] at h₁
  linarith

variable [Nonempty ι]

variable (𝓕) in
structure CoversLines (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational X
  line {θ : ℝ} : θ < 1 → ∃ P, IsLine 𝓕 P ∧ θ • 𝓕.cls X ≤ 𝓕.cls P ∧ 𝓕.cls P ≤ 𝓕.cls X ∧
    ∀ M Λ, 𝓕.Over M → 0 ≤ Λ → 𝓕.hull (P * M) Λ ≤ 𝓕.hull (X * M) Λ

omit [Nonempty ι] in
theorem coversLines_of_axes [DecidableEq ι] {a} {F : ι → ℚ≥0 → ∀ n, Sys (Ω n)} (y : 𝓕.Rational Y) (v : 𝓕.Box V a)
    (r : ∀ i b, HasRoots 𝓕 (F i b) (Pi.single i (b : ℝ))) (line : ∀ b : ι → ℚ≥0, 𝓕.Box (∏ i, F i (b i)) (b ·) → IsLine 𝓕 (Y * ∏ i, F i (b i))) :
    CoversLines 𝓕 (Y * V) := by
  refine ⟨y.mul v.even.rational, fun {θ} θ1 => ?_⟩
  have (i : ι) : ∃ b : ℚ≥0, θ * a i ≤ b ∧ b ≤ a i := by
    obtain z | p := (v.even.deg_eq ▸ deg_nonneg (𝓕 := 𝓕) V i).eq_or_lt
    · exact ⟨0, by simp [← z]⟩
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (max_lt p (mul_lt_of_lt_one_left p θ1))
    lift q to ℚ≥0 using mod_cast (max_lt_iff.1 lo).1.le
    exact ⟨q, (max_lt_iff.1 lo).2.le, hi.le⟩
  choose b lo hi using this
  have box : 𝓕.Box (∏ i, F i (b i)) (b ·) := by
    rw [← Finset.univ_sum_single fun i => (b i : ℝ)]
    induction (.univ : Finset ι) using Finset.induction with
    | empty => exact .one
    | insert i s n h => rw [Finset.prod_insert n, Finset.sum_insert n]; exact ((r i _).even.box (i := i) fun _ n => by simp [n]).mul h
  refine ⟨_, line b box, ?_, ?_, fun M Λ o l => ?_⟩
  · rw [cls_mul y v.even.rational, cls_mul y box.even.rational, box.cls_eq, v.cls_eq, smul_add, Finset.smul_sum]
    exact add_le_add (smul_le_of_le_one_left (Nef.cls _).nonneg θ1.le)
      (Finset.sum_le_sum fun i _ => by rw [smul_smul]; exact smul_le_smul_of_nonneg_right (lo i) (nef_ruling _ i).nonneg)
  · rw [cls_mul y v.even.rational, cls_mul y box.even.rational, box.cls_eq, v.cls_eq]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (hi i) (nef_ruling _ i).nonneg)
  obtain ⟨W, w, e⟩ := v.exists_factors
  have all (s : Finset ι) {M} (o : 𝓕.Over M) : 𝓕.hull ((∏ i ∈ s, F i (b i)) * M) Λ ≤ 𝓕.hull ((∏ i ∈ s, W i) * M) Λ := by
    induction s using Finset.induction generalizing M with
    | empty => rfl
    | insert i s n h =>
      rw [Finset.prod_insert n, Finset.prod_insert n, mul_assoc, mul_assoc]
      refine (hull_le_axis (w i) (r i _) (hi i) ((Over.prod fun i _ => (r i _).even.over).mul o) l).trans ?_
      simpa only [mul_left_comm (W i)] using h ((w i).over.mul o)
  rw [mul_assoc, mul_left_comm]
  refine (all _ (y.over.mul o)).trans (le_of_eq ?_)
  rw [← hullOver_univ ((Over.prod fun i _ => (w i).over).mul (y.over.mul o)) l, ← hullOver_univ ((y.over.mul v.even.over).mul o) l]
  exact congrFun (hullOver_congr (e.mono fun n e => by simp only [Pi.mul_apply, Finset.prod_apply, e]; ac_rfl)) Λ

theorem coversLines (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, ∀ V a (m : ℕ), (𝓕.scale k).Box V a → CoversLines (𝓕.scale k) ((fun n => X n ^ k n) ^ m * V) := by
  classical
  choose F f using fun (i : ι) (b : ℚ≥0) => exists_hasRoots 𝓕 (a := Pi.single i (b : ℝ)) fun j => by rw [Pi.single_apply]; positivity
  filter_upwards [eventually_countable_forall.2 fun p : ℕ × (ι → ℚ≥0) => isLine ((x.pow p.1).mul (HasRoots.prod (fun i => f i (p.2 i)) .univ).even.rational),
    eventually_countable_forall.2 fun p : ι × ℚ≥0 => slow_roots (f p.1 p.2).even.rational, x.slow] with k line roots y V a m v
  refine coversLines_of_axes (F := fun i b n => F i b n ^ k n) (y.rational.pow m) v (fun i b => (f i b).even.deg_eq ▸ roots (i, b)) fun b _ => ?_
  convert line (m, b) using 1
  funext n; simp [mul_pow, Finset.prod_pow, pow_right_comm]

theorem HasRoots.coversLines {a b} (y : HasRoots 𝓕 Y b) (v : 𝓕.Box V a)
    (h : ∀ W c Λ, 𝓕.Box W c → 0 ≤ Λ → 𝓕.hull (Y * W) Λ = min (𝓕.vol (𝓕.cls (Y * W))) Λ) : CoversLines 𝓕 (Y * V) := by
  classical
  choose F f using fun (i : ι) (b : ℚ≥0) => exists_hasRoots 𝓕 (a := Pi.single i (b : ℝ)) fun j => by rw [Pi.single_apply]; positivity
  exact coversLines_of_axes y.even.rational v f fun b w => (y.mul (.prod (fun i => f i (b i)) _)).isLine fun _ => h _ _ _ w

theorem vol_le_vol {ξ η : 𝓕.Cl} {t : ℝ} (h : Nef ξ) (h' : Nef η) (t0 : 0 ≤ t) (l : t • ξ ≤ η) : t ^ Fintype.card ι * 𝓕.vol ξ ≤ 𝓕.vol η := by
  rw [← volume_eq_vol h, ← volume_eq_vol h', ← volume_smul h t0]; exact volume_mono (h.smul t0) h' l

theorem vol_nonneg {ξ : 𝓕.Cl} (h : Nef ξ) : 0 ≤ 𝓕.vol ξ := volume_eq_vol h ▸ volume_nonneg h

theorem CoversLines.hull_eq (h : CoversLines 𝓕 X) (l : 0 ≤ Λ) : 𝓕.hull X Λ = min (𝓕.vol (𝓕.cls X)) Λ := by
  have low {Λ} (l : 0 ≤ Λ) : min (𝓕.vol (𝓕.cls X)) Λ ≤ 𝓕.hull X Λ := by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun θ => min (θ ^ Fintype.card ι * 𝓕.vol (𝓕.cls X)) Λ)
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with θ ⟨θ0, θ1⟩
    obtain ⟨P, p, lo, -, c⟩ := h.line θ1
    exact (min_le_min_right _ (vol_le_vol (.cls X) (.cls P) θ0.le lo)).trans (by simpa only [mul_one, p.hull l] using c 1 Λ .one l)
  have price {Λ} := price_hull_le_parameter₂ (Λ := Λ) h.rational.over
  refine (le_min ?_ (price l)).antisymm (low l)
  obtain z | p := (vol_nonneg (𝓕 := 𝓕) (.cls X)).eq_or_lt
  · have := hull_pow_le h.rational l
    rw [volume_eq_vol (.cls X), ← z, zero_mul] at this
    exact z ▸ not_lt.1 fun p => this.not_gt (pow_pos p _)
  obtain o | o := le_total Λ (𝓕.vol (𝓕.cls X))
  · exact (price l).trans o
  simpa [volume_eq_vol] using hull_sub_le h.rational p o ((price p.le).antisymm (by simpa using low p.le))

end
end Maass.Varieties.Growth
