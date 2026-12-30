import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SubsystemDimensions

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {X Z K N : ℕ → Sys Ω} {θ w c ε : ℝ}

structure Thin (N K : ℕ → Sys Ω) (θ : ℝ) : Prop where
  left : 𝓕.Rational N
  vol : 𝓕.vol N = 1
  within : Within 𝓕 K N 1
  degree : 1 - θ ≤ 𝓕.inter N K
  small : 𝓕.vol K ≤ θ

def Wide (X : ℕ → Sys Ω) (w : ℝ) : Prop := ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w * 𝓕.unit n)

variable {𝓕}

theorem width_pow {X : Sys Ω} (h : V.Width X w) : ∀ m : ℕ, V.Width (X ^ m) (m * w)
  | 0 => by simpa using V.width_one
  | m + 1 => by simpa [pow_succ, add_mul] using V.width_mul (width_pow h m) h

theorem Wide.scale (h : Wide 𝓕 X w) {k : ℕ → ℕ} (p : ∀ n, 0 < k n) : Wide (𝓕.scale k) (fun n => X n ^ k n) w :=
  h.mono fun n h => V.width_mono (width_pow h _) (by rw [unit_scale _ p]; linarith)

theorem frequently_twice {P : Family V → (ℕ → Sys Ω) → Prop}
    (h : ∃ᶠ k in 𝓕.slow, ∃ᶠ k' in 𝓕.slow, P ((𝓕.scale k).scale k') fun n => (N n ^ k n) ^ k' n) : ∃ᶠ k in 𝓕.slow, P (𝓕.scale k) fun n => N n ^ k n :=
  frequently_slow_of_mul (h.mp (slow_pos.mono fun k p h => h.mp (slow_pos.mono fun k' p' h => by simpa [𝓕.scale_scale p p', pow_mul] using h)))

variable [Complete Ω]

theorem Wide.vol_le (h : Wide 𝓕 X w) : 𝓕.vol X ≤ 32 * w ^ 2 :=
  vol_le_of_narrow (.of_width h) (.of_forall fun j => h.mono fun n h => .of_width (V.width_mono (width_pow h j) (by linarith)) (by norm_num))

theorem exists_term_le (V : Variety Ω) (w : ℝ) (p : 0 < c) : ∃ η > (0 : ℝ), ∀ (𝓕 : Family V) X Z, Wide 𝓕 X w → 𝓕.vol X = 1 →
    𝓕.Rational Z → 𝓕.inter X Z ≤ 2 → 𝓕.vol Z ≤ c ^ 2 / 2 →
      ∀ j : ℕ, 0 < j → ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * j * 𝓕.unit n), 𝓕.term (Z ^ j) (1 * j ^ 2) (n, p) ≤ c * j ^ 2 := by
  obtain ⟨C, width⟩ := V.pad_width
  obtain ⟨s, big⟩ := exists_nat_gt (2 * (2 + 16 * (w + C) ^ 2) ^ 2 / c ^ 2)
  have s0 : (0 : ℝ) < s := big.trans_le' (by positivity)
  refine ⟨(s : ℝ)⁻¹, by positivity, fun 𝓕 X Z x one z h v j j0 => eventually_of_pads ?_⟩
  have r : 𝓕.Rational X := .of_width x
  have η : 0 < (s : ℝ)⁻¹ * j := by positivity
  filter_upwards [(z.pow j).hullIn_le_sqrt η, pads_of_eventually (.of_forall fun n => width _ (mul_pos η (𝓕.unit_pos n)))] with P le a
  obtain ⟨a, pos⟩ := eventually_and.1 a
  have q : 𝓕.Rational fun n => (P n).1 := .of_width (a.mono fun n a => (mul_assoc C _ _).symm ▸ a)
  have b : Wide 𝓕 (X ^ j * (fun n => (P n).1) ^ s) (j * (w + C)) := by
    filter_upwards [x, a] with n x a using V.width_mono (V.width_mul (width_pow x j) (width_pow a s)) (le_of_eq (by field))
  have o := (q.mul (z.pow j)).over
  refine (tendsto_hullIn o pos (by positivity)).eventually_le_const ((le _ 1 one_pos (.refl o) _ (by positivity)).trans_lt ((Real.sqrt_lt' (by positivity)).2 ?_))
  have d : 𝓕.inter X ((fun n => (P n).1) ^ s) ≤ 16 * j * (w + C) ^ 2 := le_of_mul_le_mul_left (a := (j : ℝ))
    (by linarith [b.vol_le, vol_add_inter_le (r.pow j) (q.pow s), vol_nonneg (r.pow j), inter_pow_left r (q.pow s) j]) (by positivity)
  have y := (z.pow j).mul (q.pow s)
  have f := (vol_mul_vol_le r y).trans (pow_le_pow_left₀ (b := j * (2 + 16 * (w + C) ^ 2)) (inter_nonneg r y)
    (by rw [inter_mul r (z.pow j) (q.pow s), inter_pow r z]; linear_combination d + (j : ℝ) * h) 2)
  rw [one, one_mul] at f
  rw [div_lt_iff₀ (by positivity)] at big
  rw [← Pi.mul_def, mul_comm _ (Z ^ j)]
  exact lt_of_mul_lt_mul_left (by
    linear_combination (j ^ 2 : ℝ) * ((vol_convex (z.pow j) q s).1 + f + vol_nonneg (z.pow j) + (s : ℝ) * Family.vol_pow z j + (j ^ 2 : ℝ) * ((s : ℝ) * v + big / 2))) s0.le

variable (𝓕) in
private def Padded (N : ℕ → Sys Ω) (ε : ℝ) : Prop := ∃ O Z : ℕ → Sys Ω, (∀ᶠ n in 𝓕.𝒰, V.Narrow (O n) (ε * 𝓕.unit n) ε) ∧ 𝓕.HasShare Z (O * N) 1 ∧
  𝓕.Rational Z ∧ 𝓕.inter N Z ≤ 1 + ε ∧ 𝓕.vol Z ≤ ε ∧ 3 - 3 * ε < 𝓕.hull (N * Z) 3

private theorem frequently_padded (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (e : 0 < ε) : ∃ᶠ k in 𝓕.slow, Padded (𝓕.scale k) (fun n => N n ^ k n) ε := by
  refine frequently_twice (P := (Padded · · ε)) ((exists_nearly_null n n (by simp [v]) e).mp (n.slow_pure.mono ?_))
  rintro k ⟨⟨r, -⟩, v'⟩ ⟨O, Z, o, s, i, a, b, width⟩
  replace s := (hasShare_scale (k := k)).2 s
  have z := s.rational (o.mul r) one_pos
  refine Eventually.frequently (f := (𝓕.scale k).slow) ?_
  filter_upwards [slow_pos, slow_share s (o.mul r).over, z.slow_pure, (r.mul z).slow_pure, slow_inter r z, slow_of_eventually width]
    with k' p s' ⟨z', u⟩ ⟨pure, u'⟩ i' width
  simp only [Pi.mul_apply, mul_pow] at s' pure u'
  refine ⟨_, _, width.mono fun n h => h.mono (by rw [unit_scale _ p]; linarith) le_rfl, hasShare_scale.2 s', z'.rational, i'.trans_le ?_, u.trans_le a,
    (lt_min ?_ (by linarith)).trans_eq (pure.hull_eq zero_le_three).symm⟩
  · linarith [(within s).inter_le (o.mul r) r, inter_mul r o r, inter_self r]
  · linarith [vol_mul r z, vol_nonneg z, inter_self n]

theorem Wide.frequently_thin (h : Wide 𝓕 N w) (v : 𝓕.vol N = 1) (θ0 : 0 < θ) : ∃ᶠ k in 𝓕.slow, ∃ K, Thin (𝓕.scale k) (fun n => N n ^ k n) K θ := by
  obtain ⟨c, c0, lt⟩ := exists_between (lt_min θ0 one_pos)
  obtain ⟨η, η0, few⟩ := exists_term_le V w c0
  obtain ⟨ε, -, e, zero⟩ := exists_seq_strictAnti_tendsto' (by positivity : 0 < c ^ 2 / 2)
  refine frequently_iff.2 fun {U} u => ?_
  obtain ⟨f, large, mem⟩ := eventually_slow.1 ((Rational.of_width h).slow_pure.and u)
  choose k g pos t le one using fun i => ((frequently_padded (.of_width h) v (e i).1).and_eventually
    (slow_pos.and (slow_tendsto.and ((slow_le large).and ((Rational.of_width h).slow_pure.mono fun _ h => h.2.trans v))))).exists
  choose O Z o s z degree small full using g
  replace few i := few _ _ _ (h.scale (pos i)) (one i) (z i) ((degree i).trans (by nlinarith [(e i).2, min_le_right θ 1])) ((small i).trans (e i).2.le)
  replace full i (l : ℕ) (p : 0 < l) := eventually_lt_term (η := (l : ℝ)⁻¹) ((Rational.of_width (h.scale (pos i))).over.sourced.mul (s i).sourced)
    (by positivity) zero_le_three (full i)
  obtain ⟨i, top, g⟩ := exists_slow (l := (𝓕.𝒰 : Filter ℕ)) fun i => ((t i).eventually_ge_atTop i).and <| (le i).and <| Eventually.and (o i) <| (s i).sub.and <|
    (Metric.tendsto_nhds.1 (s i).share _ (e i).1).and <| (eventually_all_finset (.Ioc 0 i)).2 fun j m =>
      (few i j (Finset.mem_Ioc.1 m).1).and (full i j (Finset.mem_Ioc.1 m).1)
  replace g := g.mono fun n g => g _ le_rfl
  simp only [eventually_and] at g
  obtain ⟨t, le, o, sub, share, g⟩ := g
  replace g (j : ℕ) (p : 0 < j) := eventually_and.1 ((g.and (top.eventually_ge_atTop j)).mono fun n h => h.1 j (Finset.mem_Ioc.2 ⟨p, h.2⟩))
  replace zero := zero.comp top
  obtain ⟨⟨⟨n, -⟩, v'⟩, mem⟩ := mem (fun n => k (i n) n) (fun _ => pos ..) (tendsto_atTop_mono' _ t top) le
  let 𝓖 := 𝓕.scale fun n => k (i n) n
  have s : Within 𝓖 (fun n => Z (i n) n) (fun n => N n ^ k (i n) n) 1 := ⟨fun n => O (i n) n, fun δ d =>
    (o.and (zero.eventually_le_const d)).mono fun n h => h.1.mono (mul_le_mul_of_nonneg_right h.2 (𝓖.unit_pos n).le) h.2,
      sub, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (share.mono fun _ h => h.le) zero)⟩
  have z := s.rational n one_pos
  have x := (n.mul z).over.sourced
  have a : 3 ≤ 𝓖.vol _ := le_vol (n.mul z) <| ge_of_tendsto ((tendsto_hullAt x zero_le_three).comp tendsto_inv_nat) <| (eventually_gt_atTop 0).mono fun j p =>
    le_of_forall_sub_le fun δ d => le_hullAt_of_eventually x (by positivity) zero_le_three <|
      ((g j p).2.and (zero.eventually_le_const (div_pos d three_pos))).mono fun n ⟨h, (l : ε (i n) ≤ _)⟩ => h.mono fun _ h => le_trans (by linarith) h.le
  have b : 𝓖.vol (fun n => Z (i n) n) ≤ θ := not_lt.1 fun bad => by
    obtain ⟨u, lo, hi⟩ := exists_between (lt.trans_le (min_le_min_right 1 (bad.le.trans_eq (Power.vol_eq_low z))))
    obtain ⟨j, l, p⟩ := ((Power.eventually_le_hullAt_pow z.over η0 zero_le_one hi).and (eventually_gt_atTop 0)).exists
    exact lo.not_ge (l.trans ((div_le_iff₀ (by positivity)).2 (hullAt_le_of_eventually (z.pow j).over.sourced (by positivity) (by positivity) (g j p).1)))
  rw [vol_mul n z, v', v] at a
  exact ⟨_, mem, _, n, v'.trans v, s, by linarith, b⟩

end SteinbergRankThree.Hodge.Pads
