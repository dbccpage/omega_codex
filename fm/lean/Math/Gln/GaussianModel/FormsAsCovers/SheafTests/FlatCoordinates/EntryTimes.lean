import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.UnitExpansion
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.PatchesAnyRank

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Limit Tube Set Metric Filter Topology MeasureTheory
variable {n : ℕ} {P α κ : Type} [Divisors P] {c : P → Chain n} {Z : Set P} {t t' l l' : Fin n → ℤ} {w : ℝ}

theorem FlatFam.integral [TopologicalSpace α] [FirstCountableTopology α] [LocallyCompactSpace α] [Fintype κ] {f : α → (κ → ℝ) → P → ℝ}
    (h : FlatFam Z fun x : α × _ => f x.1 x.2) : FlatFam Z fun a p => ∫ s in cube κ, f a s p :=
  ⟨.integral isCompact_cube volume_cube h.1,
    (Fam.integral (f := fun a s p => -f a s p) isCompact_cube volume_cube h.2).congr fun _ _ _ => (integral_neg _).symm⟩

theorem eventually_near {Q : Label n → Prop} (h : ∀ᶠ g in 𝓝 std, Q g) : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃g⦄, dist g std ≤ ε → Q g :=
  nhdsWithin_le_nhds (eventually_closedBall_subset h)

theorem eventually_dist (C : ℝ) {r : ℝ} (h : 0 < r := by norm_num) : ∀ᶠ g : Label n in 𝓝 std, C * dist g std ≤ r :=
  (Continuous.tendsto' (by fun_prop) std 0 (by simp)).eventually_le_const h

theorem eventually_fine : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃g : Label n⦄, dist g std ≤ ε → n * dist g std ≤ 8⁻¹ := eventually_near (eventually_dist _)

theorem integral_β_pos (hw : 0 < w) : 0 < ∫ s in cube (Fin n), β w (-s) := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun s => β w (-s)) (.of_forall fun _ => (Entry.isBump_round hw).nonneg _) integrable_cube).2 <|
    Measure.measure_pos_of_mem_nhds _ (inter_mem ?_ (closedBall_mem_nhds 0 (by norm_num)))
  exact (Continuous.isOpen_support (by fun_prop)).mem_nhds (by simp [β, (Entry.isBump_round hw).zero])

theorem flat_of_expands (ht : t ≠ 0) : ∃ S ∈ 𝓝 std, ∀ Z (T : P → _ → ℝ) (g : P → Label n) (y : P → _), FlatFam Z (fun v p => T p v) →
    (∀ p ∈ Z, g p ∈ S ∧ ∃ b, Expands 8⁻¹ (T p) (g p) (y p) b) → FlatAt Z (y · t) := by
  have pos := integral_β_pos (n := n) (w := 8⁻¹) (by norm_num)
  generalize eI : ∫ s in cube (Fin n), β 8⁻¹ (-s) = I at pos
  refine ⟨_, (eventually_dist (n * ‖int t‖) (r := 8⁻¹)).and (eventually_dist (8 * n) pos), fun Z T g y F h => ?_⟩
  choose! d b E using h
  have near p (m : p ∈ Z) : comb (g p) (int t) ∈ closedBall (int t) 8⁻¹ := by
    simpa using (dist_comb (g p) std (int t)).trans (c := 8⁻¹) (by linarith [(d p m).1])
  have key p (m : p ∈ Z) v (k : v ∈ closedBall (int t) 8⁻¹) :
      |(∫ s in cube _, T p (s + v)) - (∫ s in cube _, T p s) - I * y p t| ≤ I / 2 * (T p v - y p t) := by
    have S := (E p m).series ht std
    simp only [comb_std, dist_comm std] at S
    have a s (q : s ∈ cube _) : T p (s + v) = y p t + rest 8⁻¹ (T p) (g p) (y p) (y p t) (s + v) := by
      rw [(E p m).rest_near (t := t)]; · ring
      grw [dist_triangle _ v, dist_triangle_right v _ (int t), mem_closedBall.1 k, mem_closedBall.1 (near p m), dist_add_self_left,
        mem_closedBall_zero_iff.1 q]
      norm_num
    have a' s (q : s ∈ cube _) : T p s = y p t + rest 8⁻¹ (T p) (g p) (y p) (y p t) s - y p t * β 8⁻¹ (-s) := by
      rw [(E p m).rest_near (t := 0) _ (by simpa using (mem_closedBall_zero_iff.1 q).trans (c := 3 / 4) (by norm_num))]
      simp [(E p m).zero]; ring
    have a₀ := a 0 (by simp [cube])
    generalize rest 8⁻¹ (T p) (g p) (y p) (y p t) = Q at *
    have := S.continuous
    have nn : 0 ≤ Q v := let ⟨_, _, e⟩ := S.eq; (e v).nonneg fun l => mul_nonneg (S.nonneg l) (sub_nonneg.2 (Real.cos_le_one _))
    rw [zero_add] at a₀
    rw [setIntegral_congr_fun isCompact_cube.measurableSet a, setIntegral_congr_fun isCompact_cube.measurableSet a',
      integral_sub integrable_cube integrable_cube, integral_add integrable_cube integrable_cube, integral_add integrable_cube integrable_cube,
      integral_const_mul, eI, a₀]
    refine le_trans (le_of_eq ?_) ((S.first (by positivity) (by linarith [(E p m).near]) v).trans (by nlinarith [(d p m).2]))
    congr 1; ring
  have top p m := key p m _ (near p m)
  simp +contextual only [fun p m => (E p m).eq, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at top
  constructor
  · have G := ((FlatFam.integral (f := fun v s p => T p (s + v)) (F.comp (by fun_prop))).sub
      (.integral (f := fun _ s p => T p s) (F.comp continuous_snd))).sub (F.mul (k := fun _ => I / 2) continuous_const)
    refine ((G.1.convexAt (u := fun p => I / 2 * y p t) (isCompact_closedBall (int t) 8⁻¹) (fun p m v k => ?_) fun p m => ⟨_, near p m, ?_⟩).mul
      (c := 2 / I) (by positivity)).congr fun _ _ => by field_simp
    · linarith [abs_le.1 (key p m v k)]
    · rw [top p m, (E p m).eq]; ring
  · exact F.2.convexAt (isCompact_closedBall (int t) 8⁻¹) (fun p m v k => by nlinarith [(abs_nonneg _).trans (key p m v k)])
      fun p m => ⟨_, near p m, by simp only [(E p m).eq]⟩

theorem exists_age {c : Chain n} (s : Stays c) : ∃ i, age c (Pi.single i 1) = 0 := by
  have st : start c ∈ stay c (grid n) := s.stay_eq ▸ ⟨le_rfl, sub_pos.1 s.duration_pos⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩⟩
  obtain ⟨i, h⟩ := Finite.exists_min fun i => age c (Pi.single i 1)
  have l := sub_le_self (start c) (s.age_nonneg (Pi.single i 1))
  have : start c - age c (Pi.single i 1) ∈ stay c (grid n) := by
    refine ⟨c.isLowerSet_times 1 l st.1, le_antisymm (st.2 ▸ points_mono c l) ?_⟩
    rintro - ⟨k, rfl⟩
    rw [pi_eq_sum_univ' k, map_sum]
    refine sum_mem fun j _ => map_zsmul ι (k j) _ ▸ zsmul_mem ((mem_points_iff (fun e => ?_) (st.2.ge ⟨_, rfl⟩)).2 ?_) _
    · simpa [ι] using congrArg (· j) e
    · have := h j
      simp only [age, Pi.single_eq_zero_iff, one_ne_zero, ite_false] at this ⊢; linarith
  exact ⟨i, by linarith [(s.stay_eq ▸ this).1]⟩

theorem convexAt_age {k : P → ℝ} (s : ∀ p ∈ Z, Stays (c p)) (pos : ∀ p, 0 ≤ k p)
    (h : ∀ i, ConvexAt Z fun p => k p * (age (c p) t - age (c p) (Pi.single i 1))) : ConvexAt Z fun p => k p * age (c p) t := by
  choose v a e using h
  refine ⟨_, .sup' (univ_ne c) fun i _ => a i, fun p m => le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => ?_)⟩
  · obtain ⟨i, z⟩ := exists_age (s p m)
    exact Finset.le_sup'_of_le _ (Finset.mem_univ i) (by simp [← e i m, z])
  · exact (e i m).ge.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ((s p m).age_nonneg _)) (pos p))

theorem contDiffAt_covol : ContDiffAt ℝ 1 (covol (n := n)) std :=
  .abs (by simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop) (by simp [of_std])

theorem eventually_covol : ∀ᶠ g : Label n in 𝓝 std, covol g ∈ Icc (3 / 4) (3 / 2) :=
  contDiffAt_covol.continuousAt (by apply Icc_mem_nhds <;> norm_num [covol, of_std])

def when (c : Chain n) (g : Label n) (t : Fin n → ℤ) : ℝ := if t = 0 then 0 else arrive c (comb g (int t))

theorem exists_expands {c : Chain n} {g} (st : Stays (seen c g)) (hw : 0 < w) (l : w ≤ 8⁻¹) (d : n * dist g std ≤ 8⁻¹) :
    ∃ a, Expands w (T c w) g (when c g) (fun l => a + (duration (seen c g) + age (seen c g).mirror l)) ∧
      ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t ∧ EntersWithoutShortVector c (comb g (int t)) (a + duration (seen c g)) := by
  obtain ⟨R, E⟩ := expands st hw l d
  obtain ⟨a, S, e⟩ := exists_spans st d
  have L t (z : t ≠ 0) := ((S 1).lone_comb_and_arrive_le (by simpa [seen] using st.sharp) le_rfl d z (by simp)).1
  have k (t : Fin n → ℤ) (z : t ≠ 0) : R = a := by
    have L := L t z
    have far : w < ‖comb g (int t)‖ := by linarith [le_norm_comb d z]
    simpa [E.eq, z, e] using le_antisymm (T_le L.sharp hw far (L.clear.mono (closedBall_subset_ball (by linarith)) L.lt.le) L.mem)
      (le_T L.sharp hw far (L.clear_near.mono ((closedBall_subset_ball (by linarith)).trans subset_union_left)))
  obtain rfl := k (Pi.single ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩ 1) (by simp)
  exact ⟨R, by convert E using 2; exact ite_congr rfl (fun _ => rfl) (e _), fun t z => ⟨e t z, L t z⟩⟩

namespace IsUnits
variable (U : IsUnits c)
include U

theorem mirror : IsUnits fun p => (c p).mirror := by
  obtain ⟨k, C, z, h⟩ := U.exists_size
  obtain ⟨l, A, -, a⟩ := Test.gauge_mirror_le (Fin n) k
  refine ⟨fun φ => by simpa only [Chain.mirror_G] using U.unit _, l, C * A, fun φ p => ?_⟩
  rw [Chain.mirror_G, mul_assoc C]
  exact (h _).mono (mul_le_mul_of_nonneg_left (a φ) z) p

theorem smul (g : GL (Fin n) 𝔸) : IsUnits fun p => g • c p := by
  obtain ⟨k, C, z, h⟩ := U.exists_size
  obtain ⟨A, _, a⟩ := Test.gauge_act_le (E := ℝ) g⁻¹ k
  obtain ⟨B, _, b⟩ := Test.norm_integral_le (Fin n) (E := ℝ)
  obtain ⟨M, m⟩ : ∃ M, SizeLE _ M := ⟨_, h (g⁻¹ • Chain.origin n)⟩
  obtain ⟨M', m'⟩ : ∃ M, SizeLE _ M := ⟨_, h (g⁻¹ • Test.mirror (Chain.origin n))⟩
  refine ⟨fun φ => ?_, k + (Fintype.card (Fin n) + 1), C * A + M + B * M', fun φ => ?_⟩ <;> simp only [Chain.smul_G]
  · exact sub_mem (sub_mem (U.unit _) (Submodule.smul_mem _ _ (U.unit _))) (Submodule.smul_mem _ _ (U.unit _))
  refine (((h _).sub (m.mul_left _)).sub (m'.mul_left _)).mono ?_
  have := m.nonneg
  have := m'.nonneg
  grw [a, b, φ.norm_le_gauge k, φ.gauge_mono (k.le_add_right (Fintype.card (Fin n) + 1)), φ.gauge_mono ((Fintype.card (Fin n) + 1).le_add_left k)]
  linarith

theorem flat_arrive (ht : t ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → FlatAt Z fun p => arrive (c p) (comb (g p) (int t)) := by
  obtain ⟨S, m, h⟩ := flat_of_expands (P := P) ht
  filter_upwards [eventually_near m, eventually_fine (n := n)] with ε a d Z g N
  choose! R E _ using fun p (m : p ∈ Z) => exists_expands (N.stays m) (by norm_num) le_rfl (d (N.dist_le m))
  simpa [when, ht] using h Z _ g _ (U.fam_T ..) fun p m => ⟨a (N.dist_le m), _, E p m⟩

theorem flat_age (ht : t ≠ 0) (ht' : t' ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → FlatAt Z fun p => age (seen (c p) (g p)) t - age (seen (c p) (g p)) t' := by
  filter_upwards [U.flat_arrive ht, U.flat_arrive ht', eventually_fine (n := n)] with ε a b d Z g N
  refine ((b Z g N).sub (a Z g N)).congr fun p m => ?_
  obtain ⟨r, -, e⟩ := exists_spans (N.stays m) (d (N.dist_le m))
  simp [e t ht, e t' ht']

theorem concave_stop (ht : t ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → ConvexAt Z fun p => -(duration (seen (c p) (g p)) + age (seen (c p) (g p)) t) := by
  filter_upwards [U.flat_arrive ht, U.exists_depth (univ_ne c) le_rfl, eventually_small n (r := 8⁻¹)] with ε a ⟨X, Y, _, D⟩ d Z g N
  refine ((a Z g N).1.add (.of D.concave)).congr fun p m => ?_
  obtain ⟨-, e, e'⟩ := D.eq le_rfl d (N.dist_le m) (N.stays m)
  linarith [e' t ht]

theorem convex_age (ht : t ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → ConvexAt Z fun p => age (seen (c p) (g p)) t := by
  filter_upwards [eventually_all.2 fun i => U.flat_age ht (t' := Pi.single i 1) (by simp)] with ε a Z g N
  simpa using convexAt_age (k := 1) (fun _ => N.stays) (fun _ => zero_le_one) fun i => by simpa using (a i Z g N).1

theorem flat_weight : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → ∀ (u : P → ℝ) C K (w : Label n → ℝ), FlatAt Z u →
    (∀ p ∈ Z, |u p| ≤ C * duration (seen (c p) (g p))) → LipschitzWith K w → FlatAt Z fun p => w (g p) * u p := by
  filter_upwards [eventually_all.2 fun i => U.flat_arrive (t := Pi.single i 1) (by simp), eventually_fine (n := n), eventually_small 1 (r := 16⁻¹)]
    with ε a d small Z g N u C K w F le L
  obtain ⟨Y, -, eY, h⟩ := exists_weighs_aux (x := std) (fun _ => U) fun _ => norm_std.ge
  have near {p} (m : p ∈ Z) : dist (g p) std ≤ 16⁻¹ := by linarith [N.dist_le m]
  have z p (m : p ∈ Z) : (c p).z = 0 := by simpa [seen] using (N.stays m).sharp
  have lone p (m : p ∈ Z) i : ∃ b, EntersWithoutShortVector (c p) (g p i) b ∧ |u p| ≤ |C| * (b - arrive (c p) (g p i)) := by
    obtain ⟨r, S, -⟩ := exists_spans (N.stays m) (d (N.dist_le m))
    obtain ⟨L, l⟩ := (S 1).lone (z p m) le_rfl (d (N.dist_le m)) (Finset.mem_univ i)
    exact ⟨_, L, (le p m).trans (mul_le_mul (le_abs_self C) (by linarith) (N.stays m).duration_pos.le (abs_nonneg C))⟩
  have cY i : ConvexAt Z (Y i) := (a i Z g N).1.congr fun p m => let ⟨b, L, _⟩ := lone p m i; by simpa using eY i p _ b (near m) L
  have key {w : Label n → ℝ} (L : LipschitzWith K w) : ConvexAt Z fun p => w (g p) * u p := by
    obtain ⟨M, pos, hM⟩ := (L.isBounded_image (isBounded_closedBall (x := std) (r := 16⁻¹))).exists_pos_norm_le
    obtain ⟨v, cv, e⟩ := h |C| Z u 0 (fun s e => .add (.add (.of .zero) (.mul (by positivity) (.sum cY))) (by
      obtain rfl | rfl := (abs_eq zero_le_one).1 e <;> simp [F.1, F.2])) (fun p m _ => z p m) _ _ ((lipschitzWith_smul M⁻¹).comp L)
      fun y m => by simpa [abs_of_pos pos, inv_mul_le_iff₀ pos] using hM _ ⟨y, m, rfl⟩
    exact ((ConvexAt.of cv).mul pos.le).congr fun p m => by simp [(e p m).2 _ (near m) (lone p m), field]
  exact ⟨key L, by simpa using key L.neg⟩

theorem flat_weight_on {K w S} (m : S ∈ 𝓝 std) (L : LipschitzOnWith K (w : Label n → ℝ) S) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g →
    ∀ (u : P → ℝ) C, FlatAt Z u → (∀ p ∈ Z, |u p| ≤ C * duration (seen (c p) (g p))) → FlatAt Z fun p => w (g p) * u p := by
  obtain ⟨v, L, e⟩ := L.extend_real
  filter_upwards [U.flat_weight, eventually_near m] with ε a b Z g N u C F l
  exact (a Z g N u C K v F l L).congr fun p m => by rw [e (b (N.dist_le m))]

theorem flat_mirror (hl : l ≠ 0) (hl' : l' ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g →
    FlatAt Z fun p => (covol (g p))⁻¹ * (age (seen (c p) (g p)).mirror l - age (seen (c p) (g p)).mirror l') := by
  obtain ⟨S, m, h⟩ := flat_of_expands (P := P) hl
  obtain ⟨S', m', h'⟩ := flat_of_expands (P := P) hl'
  filter_upwards [eventually_near (tendsto_dual m), eventually_near (tendsto_dual m'), eventually_fine (n := n),
    eventually_near (tendsto_dual.eventually (eventually_dist (n := n) n (r := 8⁻¹)))] with ε a a' d d' Z g N
  choose! R b E using fun p (m : p ∈ Z) => expands_mirror (N.stays m) (by norm_num) le_rfl (d (N.dist_le m)) (d' (N.dist_le m))
  refine ((h' Z _ _ _ (U.mirror.fam_T ..) fun p m => ⟨a' (N.dist_le m), _, E p m⟩).sub
    (h Z _ _ _ (U.mirror.fam_T ..) fun p m => ⟨a (N.dist_le m), _, E p m⟩)).congr fun p _ => ?_
  simp [hl, hl', mul_sub]

theorem flat_coage (hl : l ≠ 0) (hl' : l' ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → ∀ C,
    (∀ p ∈ Z, |age (seen (c p) (g p)).mirror l - age (seen (c p) (g p)).mirror l'| ≤ C * duration (seen (c p) (g p))) →
    FlatAt Z fun p => age (seen (c p) (g p)).mirror l - age (seen (c p) (g p)).mirror l' := by
  obtain ⟨K, S, m, L⟩ := (contDiffAt_covol (n := n)).exists_lipschitzOnWith
  filter_upwards [U.flat_weight_on m L, U.flat_mirror hl hl', eventually_near (eventually_covol (n := n))] with ε a b k Z g N C le
  have pos {p} (m : p ∈ Z) : 0 < covol (g p) := by linarith [(k (N.dist_le m)).1]
  refine (a Z g N _ ((3 / 4)⁻¹ * C) (b Z g N) fun p m => ?_).congr fun p m => (mul_inv_cancel_left₀ (pos m).ne' _).symm
  grw [abs_mul, abs_inv, abs_of_pos (pos m), ← (k (N.dist_le m)).1, le p m, mul_assoc]

theorem convex_coage (hl : l ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g →
    ∃ H, IsConvex H ∧ ∀ p ∈ Z, age (seen (c p) (g p)).mirror l ≤ H p ∧ H p ≤ 2 * age (seen (c p) (g p)).mirror l := by
  filter_upwards [eventually_all.2 fun i => U.flat_mirror hl (l' := Pi.single i 1) (by simp), eventually_near (eventually_covol (n := n))] with ε a k Z g N
  obtain ⟨H, cH, e⟩ := (convexAt_age (fun _ m => (N.stays m).mirror) (fun p => inv_nonneg.2 (abs_nonneg _ : 0 ≤ covol (g p)))
    fun i => (a i Z g N).1).mul (c := 3 / 2) (by norm_num)
  refine ⟨H, cH, fun p m => ?_⟩
  obtain ⟨k, k'⟩ := k (N.dist_le m)
  have pos : 0 < covol (g p) := by linarith
  have := (N.stays m).mirror.age_nonneg l
  rw [← e m]
  change _ ≤ _ * ((covol _)⁻¹ * _) ∧ _ * ((covol _)⁻¹ * _) ≤ _
  constructor <;> field_simp <;> nlinarith

end IsUnits
end FormsAsCovers.Tests.Flat
