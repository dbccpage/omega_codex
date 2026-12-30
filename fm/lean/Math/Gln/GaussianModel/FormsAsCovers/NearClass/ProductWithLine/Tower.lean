import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Product
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Slices

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety Grand.Limit GaussianFoundations.Laurent FormsAsCovers.Graph Tests Filter Topology Finset
open Toric (lin)
variable {K P E : Type} [OpField K] [AddCommGroup E] {d : ℕ} [Meets d P] {M δ c : ℝ}

variable (P) in
theorem exists_lipschitz (z : 0 < M) : ∃ C ≥ 0, ∀ ε > 0, ∀ u v : P → ℝ, IsConvex u → IsConvex v →
    (∀ p, |u p| ≤ M * weak p ∧ |v p| ≤ M * weak p ∧ |u p - v p| ≤ ε * weak p) → volume u ≤ volume v + C * ε := by
  obtain ⟨C, b⟩ := exists_weak_bound P
  refine ⟨(d + 1) * |M ^ d * C| / (d + 1).factorial, by positivity, fun ε p u v x y h => ?_⟩
  rw [← sub_le_iff_le_add', volume, volume, ← sub_div, div_mul_eq_mul_div, ← map_sub, ← geom_sum₂_mul, sum_mul, map_sum]
  gcongr
  refine (sum_le_card_nsmul _ _ (|M ^ d * C| * ε) fun i m => ?_).trans (by simp [mul_assoc])
  obtain ⟨t, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := i) (by simpa using m)
  have := b ε p M z (u - v) (fun j => if j ∈ t then u else v) (x.isDivisor.sub y.isDivisor) (fun _ => by split <;> assumption) (h · |>.2.2)
    fun _ p => by split; exacts [(h p).1, (h p).2.1]
  simpa [apply_ite cl, prod_ite, filter_notMem_eq_sdiff, card_univ_sdiff, mul_comm] using (le_of_abs_le this).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p.le)

theorem exists_bound (S : Stage K P) {Q} (q : IsPolytope Q) :
    ∃ M > 0, (∀ υ, |Q (pairVal 0 υ)| ≤ M * |υ|) ∧ ∀ x, |Q (val S x) - Q (pairVal 0 x.2)| ≤ M * weak x.1 := by
  refine q.induction (fun φ => ?_) fun Q φ _ ⟨N, z, a, b⟩ => ?_ <;> obtain ⟨M, p, l⟩ := (IsConvex.of_unit (S.unit φ.1)).isDivisor.le_weak
  · refine ⟨M + |(φ.2 : ℝ)|, by positivity, fun υ => by simp [add_mul, p], fun x => ?_⟩
    simpa using (l x.1).trans (mul_le_mul_of_nonneg_right (by simp) (weak_pos _).le)
  have n := abs_nonneg (φ.2 : ℝ)
  refine ⟨M + |(φ.2 : ℝ)| + N, by positivity, fun υ => abs_max_le_max_abs_abs.trans (max_le ?_ ((a υ).trans (by gcongr; linarith))), fun x => ?_⟩
  · simp; gcongr; linarith
  have := weak_pos x.1
  exact (abs_max_sub_max_le_max ..).trans (max_le (le_of_eq_of_le (by simp) ((l x.1).trans (by gcongr; linarith))) ((b x).trans (by gcongr; linarith)))

theorem le_of_bounded {Q : Val (E × ℚ) → ℝ} (q : IsPolytope Q) {t : ℝ} (h : ∀ υ, t * υ ≤ Q (pairVal 0 υ) + δ * |υ| + c) (υ) : t * υ ≤ Q (pairVal 0 υ) + δ * |υ| := by
  by_contra! l
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) c
  have := h (n * υ)
  rw [show pairVal (0 : Val E) (n * υ) = (n : ℝ) • pairVal 0 υ from AddMonoidHom.ext fun _ => by simp [mul_left_comm], q.map_smul n.cast_nonneg, abs_mul, n.abs_cast] at this
  rw [nsmul_eq_mul] at k; linarith

@[simp] theorem band_pairVal_eq_mul_abs {t : ℚ} (p : 0 ≤ t) (G : Val E) (υ) : band (-t) t (pairVal G υ) = t * |υ| := by
  simp [abs_eq_max_neg, mul_max_of_nonneg _ _ (Rat.cast_nonneg (K := ℝ) |>.2 p), max_comm]

theorem weight_pos (x : P × ℝ) : 0 < weak x.1 + |x.2| := add_pos_of_pos_of_nonneg (weak_pos _) (abs_nonneg _)

variable {S : ℕ → Stage K P} {u v : P × ℝ → ℝ} {Q Q' : ∀ n, Val ((S n).E × ℚ) → ℝ}

theorem exists_nonneg_rat_seq_tendsto (p : 0 ≤ c) : ∃ q : ℕ → ℚ, (∀ n, 0 ≤ q n) ∧ Tendsto (fun n => (q n : ℝ)) late (𝓝 c) :=
  let ⟨q, _, l, t⟩ := c.exists_seq_rat_strictAnti_tendsto; ⟨q, fun n => mod_cast p.trans (l n).le, t.mono_left Nat.hyperfilter_le_atTop⟩

namespace Tends

theorem old {D R} (h : Stage.Near S D R) : Tends S (D ∘ Prod.fst) fun n => up (R n) := ⟨fun n => isPolytope_up (h.2 n), fun ε p =>
  (h.3 ε p).mono fun _ h x => by simpa using (h x.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg x.2)) p.le)⟩

theorem zero : Tends S 0 0 := old .zero

theorem unit {q : ℕ → ℚ} (t : Tendsto (fun n => (q n : ℝ)) late (𝓝 c)) : Tends S (c • Prod.snd) fun n => lin (0, q n) := ⟨by simp, fun ε p =>
  (t.eventually (eventually_abs_sub_lt c p)).mono fun n l x => by simp [← sub_mul]; gcongr; simp [(weak_pos x.1).le]⟩

theorem add (h : Tends S u Q) (k : Tends S v Q') : Tends S (u + v) (Q + Q') := ⟨fun n => (h.1 n).add (k.1 n), fun ε q =>
  ((h.2 _ (half_pos q)).and (k.2 _ (half_pos q))).mono fun _ h p => by have := h.1 p; have := h.2 p; dsimp; grind⟩

theorem sup (h : Tends S u Q) (k : Tends S v Q') : Tends S (u ⊔ v) (Q ⊔ Q') := ⟨fun n => (h.1 n).sup (k.1 n), fun ε q =>
  ((h.2 ε q).and (k.2 ε q)).mono fun _ h p => (abs_max_sub_max_le_max ..).trans (max_le (h.1 p) (h.2 p))⟩

theorem bound (h : Tends S u Q) : ∃ M > 0, (∀ x, |u x| ≤ M * (weak x.1 + |x.2|)) ∧ ∀ᶠ n in late, ∀ x, |Q n (val (S n) x)| ≤ M * (weak x.1 + |x.2|) := by
  obtain ⟨n, l⟩ := (h.2 1 one_pos).exists
  obtain ⟨M, z, a, b⟩ := exists_bound (S n) (h.1 n)
  have k x : |u x| ≤ (M + 1) * (weak x.1 + |x.2|) := by have := l x; have := a x.2; have := b x; generalize |x.2| = y at *; grind
  exact ⟨M + 2, by positivity, fun x => by linarith [k x, weight_pos x], (h.2 1 one_pos).mono fun n l x => by
    linarith [k x, l x, abs_sub_abs_le_abs_sub (Q n (val (S n) x)) (u x)]⟩

theorem smul (h : Tends S u Q) {q : ℕ → ℚ} (p : ∀ n, 0 ≤ q n) (t : Tendsto (fun n => (q n : ℝ)) late (𝓝 c)) : Tends S (c • u) fun n => (q n : ℝ) • Q n := by
  refine ⟨fun n => (h.1 n).ratCast_smul (p n), fun ε z => ?_⟩
  obtain ⟨M, _, -, b⟩ := h.bound
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt z (M + |c|)
  filter_upwards [b, h.2 δ p, t.eventually (eventually_abs_sub_lt c p)] with n b h t x
  have := weight_pos x
  rw [show ((q n : ℝ) • Q n) (val (S n) x) - (c • u) x = (q n - c) * Q n (val (S n) x) + c * (Q n (val (S n) x) - u x) by dsimp; ring]
  grw [abs_add_le, abs_mul, abs_mul, t, b, h, ← s]; linarith

theorem limit (h : ∀ ε > 0, ∃ v Q, Tends S v Q ∧ ∀ x, |u x - v x| ≤ ε * (weak x.1 + |x.2|)) : ∃ Q, Tends S u Q := by
  obtain ⟨J, top, f⟩ := Tower.exists_slow (F := fun n j => ∃ Q, IsPolytope Q ∧ (0 < j → ∀ x, |Q (val (S n) x) - u x| ≤ 1 / (j + 1) * (weak x.1 + |x.2|)))
    (fun _ => ⟨0, .zero, nofun⟩) fun j => by
    obtain ⟨v, Q, k, l⟩ := h (1 / (j + 1) / 2) (by positivity)
    exact (k.2 (1 / (j + 1) / 2) (by positivity)).mono fun n m => ⟨_, k.1 n, fun _ x => (abs_sub_le _ (v x) _).trans (by linarith [m x, l x, abs_sub_comm (u x) (v x)])⟩
  choose Q q w using f
  refine ⟨Q, q, fun ε z => ?_⟩
  filter_upwards [top.eventually_gt_atTop 0, top.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)] with n a b x
  exact (w n a x).trans (mul_le_mul_of_nonneg_right b (weight_pos x).le)

theorem levels (h : Tends S u Q) (p : 0 < δ) : ∃ M > 0, ∀ᶠ n in late, ∀ t, Level (Q n) t → |(t : ℝ)| ≤ M ∧ ∀ x, t * x.2 ≤ u x + 3 * δ * |x.2| + M * weak x.1 := by
  obtain ⟨m, l⟩ := (h.2 δ p).exists
  obtain ⟨M, z, a, b⟩ := exists_bound (S m) (h.1 m)
  obtain ⟨o⟩ := Divisors.nonempty P
  refine ⟨M + 2 * δ, by positivity, (h.2 δ p).mono fun n k t lev => ?_⟩
  obtain ⟨N, -, -, c⟩ := exists_bound (S n) (h.1 n)
  simp only [abs_le] at a b c k l
  have key := le_of_bounded (t := t) (δ := 2 * δ) (c := (N + M + 2 * δ) * weak o) (h.1 m) fun υ => by
    linarith [lev υ, (c (o, υ)).1, (k (o, υ)).2, (l (o, υ)).1, (b (o, υ)).2]
  refine ⟨?_, fun x => by linarith [key x.2, (l x).2, (b x).1, mul_pos p (weak_pos x.1)]⟩
  have x := key 1; have y := key (-1); have e := (a 1).2; have f := (a (-1)).2
  simp only [abs_neg, abs_one] at x y e f
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Tends

variable [Algebra ℚ K]

variable (K P) in
theorem exists_compare (z : 0 < M) : ∃ C, ∀ (S : Stage K P) {Q Q'}, IsPolytope Q → IsPolytope Q' → ∀ ε > 0,
    (∀ t, Level Q' t → |(t : ℝ)| ≤ M ∧ ∀ x, t * x.2 ≤ Q (val S x) + M * weak x.1) → (∀ p, Q' (val S (p, 0)) ≤ M * weak p ∧ Q (val S (p, 0)) ≤ M * weak p) →
    (∀ x, Q' (val S x) ≤ Q (val S x) + ε * weak x.1) → (cylinder S.X).Y.vol Q' ≤ (cylinder S.X).Y.vol Q + C * ε := by
  obtain ⟨C, pos, lip⟩ := exists_lipschitz P (mul_pos two_pos z)
  refine ⟨2 * M * (C * 2), fun S Q Q' q q' ε p lev top le => ?_⟩
  obtain ⟨N, -, -, b⟩ := exists_bound S q
  obtain ⟨o⟩ := Divisors.nonempty P
  have L {t} (h : Level Q' t) : Level Q t := by
    simpa [Level] using le_of_bounded (t := t) (δ := 0) (c := (N + M) * weak o) q fun υ => by linarith [(lev t h).2 (o, υ), le_of_abs_le (b (o, υ))]
  have k {t} (h : Level Q' t) p : -(M * weak p) ≤ slice Q t (S.val p) ∧ slice Q t (S.val p) ≤ M * weak p ∧ slice Q' t (S.val p) ≤ M * weak p ∧
      slice Q' t (S.val p) - ε * weak p ≤ slice Q t (S.val p) :=
    ⟨(((L h).slice q).2 ..).2 fun υ => by linarith [(lev t h).2 (p, υ)], by linarith [(L h).le q (S.val p) 0, (top p).2], by linarith [h.le q' (S.val p) 0, (top p).1],
      (((L h).slice q).2 ..).2 fun υ => by linarith [h.le q' (S.val p) υ, le (p, υ)]⟩
  refine ((cylinder S.X).vol_le (c := C * (2 * ε)) q q' (fun t h => ⟨L h, (lev t h).1⟩) (by positivity) fun s t x y => ?_).trans_eq (by ring)
  have a := ((L x).slice q).1; have b := ((L y).slice q).1
  have c := ((x.slice q').1.sup a).add ((y.slice q').1.sup b)
  rw [S.vol c, S.vol (a.add b)]
  refine lip _ (by positivity) _ _ (S.convex c) (S.convex (a.add b)) fun o => ?_
  have x := k x o; have y := k y o; have z := mul_pos p (weak_pos o)
  simp only [Function.comp, Pi.add_apply, Pi.sup_apply, mul_assoc]
  clear * - x y z; grind

abbrev cylinderVolumes (Q : ∀ n, Val ((S n).E × ℚ) → ℝ) (n : ℕ) : ℝ := (cylinder (S n).X).Y.vol (Q n)

theorem Tends.exists_limit (h : Tends S u Q) : ∃ a, Tendsto (cylinderVolumes Q) late (𝓝 a) := by
  obtain ⟨M, z, -, b⟩ := h.bound
  obtain ⟨N, z', l⟩ := h.levels one_pos
  obtain ⟨m, lt⟩ := exists_rat_gt (M + N)
  have p : (0 : ℝ) < m := by linarith
  have p' : 0 ≤ m := mod_cast p.le
  obtain ⟨C, k⟩ := exists_compare K P p
  refine ((isCompact_Icc (a := 0) (b := (m - -m : ℝ) * volume (0 : P → ℝ) + C * m)).ultrafilter_le_nhds' (late.map (cylinderVolumes Q)) (mem_map.2 ?_)).imp fun _ => And.right
  filter_upwards [b, l] with n b l
  replace b x := (le_of_abs_le (b x)).trans (mul_le_mul_of_nonneg_right (show M ≤ m by linarith) (weight_pos x).le)
  refine ⟨ENNReal.toReal_nonneg, (k (S n) (Q := band (-m) m) isPolytope_line_band (h.1 n) m p (fun t h => ?_) (fun o => ⟨by simpa using b (o, 0), ?_⟩) fun x => ?_).trans_eq ?_⟩
  · have a : |(t : ℝ)| ≤ m := by linarith [(l t h).1]
    exact ⟨a, fun x => le_add_of_le_of_nonneg (by grw [band_pairVal_eq_mul_abs p', ← a, ← abs_mul, ← le_abs_self]) (mul_pos p (weak_pos _)).le⟩
  · simpa using (mul_pos p (weak_pos o)).le
  · rw [band_pairVal_eq_mul_abs p']; linarith [b x]
  · have := (cylinder (S n).X).vol .zero (neg_le_self p')
    rw [(S n).vol .zero, show up (0 : Val (S n).E → ℝ) = 0 from rfl, zero_add] at this
    simp [this]

theorem Tends.limit_le (h : Tends S u Q) (k : Tends S u Q') {a a'} (s : Tendsto (cylinderVolumes Q) late (𝓝 a)) (t : Tendsto (cylinderVolumes Q') late (𝓝 a')) : a' ≤ a := by
  obtain ⟨b, r⟩ := (((unit (q := fun _ => -1) tendsto_const_nhds).sup (unit (q := fun _ => 1) tendsto_const_nhds)).add h).exists_limit
  refine le_of_forall_pos_le_add fun η z => ?_
  obtain ⟨δ, p, one, small⟩ : ∃ δ : ℚ, (0 : ℝ) < δ ∧ δ ≤ 1 ∧ δ * b ≤ η / 2 := by
    obtain ⟨c, p, l⟩ := exists_pos_mul_lt (half_pos z) |b|
    obtain ⟨δ, q, m⟩ := exists_rat_btwn (lt_min p one_pos)
    exact ⟨δ, q, mod_cast (lt_min_iff.1 m).2.le, by grw [← l, le_abs_self b, (lt_min_iff.1 m).1, mul_comm]⟩
  obtain ⟨M, pM, lev⟩ := k.levels (div_pos p four_pos)
  obtain ⟨N, pN, bd, -⟩ := h.bound
  obtain ⟨C, le⟩ := exists_compare K P (M := M + N + δ) (by positivity)
  obtain ⟨ε, ⟨q, l⟩, tiny⟩ := (Eventually.and (Ioo_mem_nhdsGT (div_pos p four_pos)) (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun ε : ℝ => C * (2 * ε)) (by fun_prop) 0 0 (by simp)).eventually_le_const (half_pos z)))).exists
  refine (le_of_tendsto_of_tendsto t ((s.add (r.const_mul (δ : ℝ))).add_const (C * (2 * ε))) ?_).trans (by linarith)
  filter_upwards [lev, h.2 ε q, k.2 ε q] with n lev e f
  simp only [abs_le] at e f bd
  have w (o : P) := And.intro (mul_le_mul_of_nonneg_right l.le (weak_pos o).le) (And.intro (mul_pos q (weak_pos o)) (And.intro (mul_pos pM (weak_pos o)) (mul_pos pN (weak_pos o))))
  have y (υ : ℝ) := mul_le_mul_of_nonneg_right l.le (abs_nonneg υ)
  refine (le (S n) ((isPolytope_line_band.ratCast_smul (q := δ) (mod_cast p.le)).add (h.1 n)) (k.1 n) _ (by positivity) ?_ ?_ ?_).trans
    (add_le_add (vol_add_le (B := band (-1) 1) _ (h.1 n) isPolytope_line_band (mod_cast p.le) one) le_rfl) <;>
    simp only [Pi.add_apply, Pi.smul_apply, band_pairVal_eq_mul_abs zero_le_one, smul_eq_mul, Rat.cast_one, abs_zero]
  · exact fun t m => ⟨by linarith [(lev t m).1], fun x => by linarith [(lev t m).2 x, (e x).1, w x.1, y x.2]⟩
  · intro o
    have e := (e (o, 0)).2; have f := (f (o, 0)).2; have g := (bd (o, 0)).2
    simp only [abs_zero] at e f g
    constructor <;> linarith [w o]
  · exact fun x => by linarith [(e x).1, (f x).2, y x.2, mul_nonneg q.le (abs_nonneg x.2)]

variable (S) in
theorem exists_vol (u) : ∃ a, ∀ {Q}, Tends S u Q → Tendsto (cylinderVolumes Q) late (𝓝 a) := by
  by_cases! h : ∃ Q, Tends S u Q
  · obtain ⟨Q, h⟩ := h
    obtain ⟨a, s⟩ := h.exists_limit
    exact ⟨a, fun k => k.exists_limit.elim fun b t => by rwa [← (h.limit_le k s t).antisymm (k.limit_le h t s)]⟩
  · exact ⟨0, fun k => (h _ k).elim⟩

variable (S) in
def size (u : P × ℝ → ℝ) : ℝ := (exists_vol S u).choose

theorem Tends.tendsto (h : Tends S u Q) : Tendsto (cylinderVolumes Q) late (𝓝 (size S u)) := (exists_vol S u).choose_spec h

theorem Tends.narrow (h : Tends S u Q) (j : ℕ) : Tends S (((1 / (j + 1) : ℚ) : ℝ) • u) fun n => ((1 / (j + 1) : ℚ) : ℝ) • Q n :=
  h.smul (fun _ => by positivity) tendsto_const_nhds

theorem Tends.tendsto_narrow (h : Tends S u Q) (p : 0 ≤ Q) (k : Tends S v Q') : Tendsto (fun j : ℕ => size S (((1 / (j + 1) : ℚ) : ℝ) • u + v)) atTop (𝓝 (size S v)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun j => le_of_tendsto_of_tendsto' k.tendsto ((h.narrow j).add k).tendsto fun n =>
    vol_mono _ (le_add_of_nonneg_left (smul_nonneg (by positivity) (p n)))) fun j => le_of_tendsto_of_tendsto' ((h.narrow j).add k).tendsto
      (k.tendsto.add ((h.add k).tendsto.const_mul _)) fun n => vol_add_le _ (k.1 n) (h.1 n) (by positivity) (div_le_self zero_le_one (by simp))
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (size S (u + v))).const_add (size S v)

theorem Tends.point {q : ℕ → ℚ} (p : 0 ≤ c) (t : Tendsto (fun n => (q n : ℝ)) late (𝓝 c)) : Tends S (c • pt) fun n => band 0 (q n) := by
  convert! (unit (S := S) (q := fun _ => 0) tendsto_const_nhds).sup (unit t) using 1
  ext; simp [pt, mul_max_of_nonneg _ _ p, max_comm]

theorem size_pt {D R} (h : Stage.Near S D R) (p : 0 ≤ c) : size S (D ∘ Prod.fst + c • pt) = c * volume D :=
  let ⟨_, z, t⟩ := exists_nonneg_rat_seq_tendsto p
  tendsto_nhds_unique ((Tends.old h).add (.point p t)).tendsto <| (t.mul (h.3.volume (fun n => (S n).convex (h.2 n)) h.1)).congr fun n =>
    .trans (by simp [(S n).vol (h.2 n)]) ((cylinder (S n).X).vol (h.2 n) (z n)).symm

variable (S) (big : ∃ D Q, Stage.Near S D Q ∧ 0 < volume (D ⊔ 0))

def tower : Tower K (d + 1 + 1) (P × ℝ) where
  E n := (S n).E × ℚ
  X n := (cylinder (S n).X).Y
  Near := Tends S
  polytope := Tends.polytope
  zero := .zero
  add := .add
  sup := .sup
  smul h p := let ⟨_, z, t⟩ := exists_nonneg_rat_seq_tendsto p; ⟨_, h.smul z t⟩
  vol := size S
  tendsto := Tends.tendsto
  narrow := by
    obtain ⟨D, Q, h, p⟩ := big
    replace h := h.sup .zero
    have k := (Tends.old h).add (.point (q := fun _ => 1) (by simp) tendsto_const_nhds)
    have z : 0 ≤ (fun n => up ((Q ⊔ 0) n)) + fun n => band (E := (S n).E) 0 1 := fun n G => add_nonneg le_sup_right (le_max_of_le_left G.map_zero.ge)
    generalize ((fun n => up ((Q ⊔ 0) n)) + fun n => band (E := (S n).E) 0 1) = R at k z
    replace z : ∀ n G, 0 ≤ R n G := z
    refine ⟨_, fun j n => ((1 / (j + 1) : ℚ) : ℝ) • R n, fun i j l n G => mul_le_mul_of_nonneg_right (by gcongr) (z n G),
      fun j => ⟨k.narrow j, by exact fun n G => mul_nonneg (by positivity) (z n G), ?_⟩,
      fun _ _ => k.tendsto_narrow z⟩
    rw [Rat.cast_one, one_smul, smul_add]
    refine lt_of_lt_of_eq ?_ (size_pt (h.smul (q := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds) (by positivity)).symm
    rw [volume, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; exact mul_pos (by positivity) (mul_pos (by positivity) p)

def hom : (Stage.tower S big).Hom (tower S big) Prod.fst where
  f n := .inl (S n).E ℚ
  map n := (cylinder (S n).X).map
  excess {n} v _ p := ((cylinder (S n).X).excess (Set.finite_singleton v) p).trans_eq (congrArg (excess K _ · ∅) Set.image_singleton)
  near := Tends.old
  narrow := by
    have ⟨D, Q, h, p⟩ := big
    replace h := h.sup .zero
    refine ⟨_, _, ?_, fun j => ⟨h.smul (q := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds, ?_, ?_⟩,
      fun _ _ => (Tends.old h).tendsto_narrow fun _ _ => le_sup_right⟩
    · exact fun i j l n G => mul_le_mul_of_nonneg_right (by gcongr) le_sup_right
    · exact fun n G => mul_nonneg (by positivity) le_sup_right
    · change 0 < volume _
      rw [volume, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; exact mul_pos (by positivity) p

theorem unit_mem (c : ℝ) : c • Prod.snd ∈ (tower S big).space.Convex :=
  let ⟨_, _, _, t⟩ := c.exists_seq_rat_strictAnti_tendsto; ⟨_, Tends.unit (t.mono_left Nat.hyperfilter_le_atTop)⟩

theorem pt_mem : pt ∈ (tower S big).space.Convex := by simpa using! (tower S big).space.sup_mem (unit_mem S big 1) (zero_mem _)

theorem closed (u) : ∀ w ∈ (tower S big).space.Div, (∀ ε > 0, ∃ v ∈ (tower S big).space.Convex, ∀ x, |u x - v x| ≤ ε * w x) → u ∈ (tower S big).space.Convex := by
  intro w m h
  obtain ⟨M, l⟩ : ∃ M, ∀ x, |w x| ≤ M * (weak x.1 + |x.2|) := Submodule.span_induction (s := ((tower S big).space.Convex : Set (P × ℝ → ℝ)))
    (p := fun (w : P × ℝ → ℝ) _ => ∃ M, ∀ x, |w x| ≤ M * (weak x.1 + |x.2|))
    (fun v (h : ∃ Q, Tends S v Q) => h.choose_spec.bound.imp fun _ h => h.2.1) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, fun x => (abs_add_le ..).trans (by linarith [a x, b x])⟩)
    (fun c _ _ ⟨M, a⟩ => ⟨|c| * M, fun x => (abs_mul c _).trans_le (by grw [a x, mul_assoc])⟩) m
  refine Tends.limit fun ε p => ?_
  obtain ⟨δ, q, s⟩ := exists_pos_mul_lt p M
  obtain ⟨v, ⟨Q, k⟩, e⟩ := h δ q
  exact ⟨v, Q, k, fun x => by have := weight_pos x; grw [e, le_abs_self (w x), l, ← s]; linarith⟩

theorem vol_pt {D} (h : D ∈ (Stage.tower S big).space.Convex) {c : ℝ} (p : 0 ≤ c) : (tower S big).vol (D ∘ Prod.fst + c • pt) = c * volume D :=
  h.elim fun _ h => size_pt h p

omit [Algebra ℚ K] in
theorem exists_near {u : P × ℝ → ℝ} (h : IsConvex u) : ∃ s ⊆ (units P : Set (P → ℝ)), s.Countable ∧
    ∀ S : ℕ → Stage K P, (∀ v ∈ s, ∀ᶠ n in late, (S n).Has v) → ∃ Q, Tends S u Q := by
  replace h : Gen u := h
  induction h with
  | old h => exact (Stage.exists_near (K := K) h).imp fun _ h => ⟨h.1, h.2.1, fun S m => (h.2.2 S m).elim fun _ h => ⟨_, .old h⟩⟩
  | unit c => exact let ⟨_, _, _, t⟩ := c.exists_seq_rat_strictAnti_tendsto; ⟨∅, by simp, by simp, fun _ _ => ⟨_, .unit (t.mono_left Nat.hyperfilter_le_atTop)⟩⟩
  | smul p _ h => exact let ⟨_, z, t⟩ := exists_nonneg_rat_seq_tendsto p; h.imp fun _ h => ⟨h.1, h.2.1, fun S m => (h.2.2 S m).elim fun _ h => ⟨_, h.smul z t⟩⟩
  | add _ _ a b | sup _ _ a b =>
    obtain ⟨⟨s, l, c, a⟩, t, k, e, b⟩ := And.intro a b
    refine ⟨s ∪ t, Set.union_subset l k, c.union e, fun S m => ?_⟩
    obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (a S fun v i => m v (.inl i)) (b S fun v i => m v (.inr i))
    first | exact ⟨_, a.add b⟩ | exact ⟨_, a.sup b⟩
  | limit v _ l h =>
    choose s m c h using fun j : ℕ => h (1 / (j + 1)) (by positivity)
    refine ⟨⋃ j, s j, Set.iUnion_subset m, Set.countable_iUnion c, fun S a => Tends.limit fun ε p => ?_⟩
    obtain ⟨j, k⟩ := exists_nat_one_div_lt p
    exact ⟨_, (h j S fun v m => a v (Set.mem_iUnion.2 ⟨j, m⟩)).imp fun _ h => ⟨h, fun x => by have := majorant_pos x.1; grw [l _ (by positivity), k, le_weak]⟩⟩

end FormsAsCovers.Near.Line
