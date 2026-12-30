import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Limit
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.NearlyGenericTranslate
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Scales

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Constants Filter Topology MeasureTheory
open scoped ENNReal

variable [SteinbergRankThree.Datum] {O : Origin} [Sheaves O.L] [Places O.L] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} {N : Cover Θ Z} {k K : Lin} [Tensor k] [Complete k] [Tensor K]
  {ι : Type} [Finite ι] {B : O.L.Sub ι} {η ε : ℝ} {δ : ℝ≥0∞}

def KeepsAt (s : Finset (CoverTest N)) (η θ : ℝ) (e : ℕ+) (v : O.L.Place) : Prop :=
  ∀ t ∈ s, rk (t.1.2.2.2.map t.1.2.2.1) - η ≤ testAt (ellDiv O.W) v (θ * e) t.1.2.2.1 (N.act (Z.real (Real.log e)) t.1.2.2.2)

theorem eventually_keepsAt (s : Finset (CoverTest N)) (p : 0 < η) (q : 0 < δ) :
    ∀ᶠ θ in atTop, ∀ e, placesOf (ellDiv O.W) {v | ¬KeepsAt s η θ e v} ≤ δ := by
  have h := placeLaw_ellDiv O.W
  generalize placesOf (ellDiv O.W) = μ at h
  have := h.isProbability
  obtain ⟨d, z, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := s.card) (by simp) q.ne'
  have one {m n} (f : GaussianFoundations.Mat (Fin m) (Fin n)) {X} (x : N.field X) : ∀ᶠ θ in atTop, ∀ e : ℕ+,
      μ {v | η ≤ rk (X.map f) - testAt (ellDiv O.W) v (θ * e) f (N.act (Z.real (Real.log e)) X)} ≤ d := by
    obtain ⟨A, a, near, C, bdl⟩ := Twist.exists_finiteHeight N x (mul_pos p (NNReal.coe_pos.2 z))
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_div_atTop (C / ddeg (ellDiv O.W))).eventually_le_const (sub_pos.2 near)] with θ pos l e
    have big : (0 : ℝ) < e := mod_cast e.2
    obtain ⟨b, height⟩ := bdl (Z.real (Real.log e))
    have int := h.integral_loss_le_add f (N.act (Z.real (Real.log e)) X) b (mul_pos pos big)
    rw [← (N.act (Z.real (Real.log e))).rk_eq (N.field.map x), (N.act _).map_map f x, ← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
    refine le_of_mul_le_mul_left (((mul_meas_ge_le_integral_of_nonneg (.of_forall (by simp)) (by fun_prop) η).trans int).trans ?_) p
    refine le_trans (add_le_add ?_ (by simp [a, x])) (le_sub_iff_add_le.1 l)
    have := SteinbergRankThree.Place.log_pos
    grw [ddeg_ellDiv_eq_log, height, Z.exp_real, Real.exp_log big, id]; exact le_of_eq (by field_simp)
  filter_upwards [s.eventually_all.2 fun t _ => one t.1.2.2.1 t.2] with θ l e
  refine le_trans (measure_mono fun v n => ?_) ((measure_biUnion_finset_le s _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun t m => l t m e).trans (by simpa [mul_comm] using small.le)))
  obtain ⟨t, m, n⟩ := not_forall₂.1 n
  exact Set.mem_iUnion₂.2 ⟨t, m, le_sub_comm.1 (not_le.1 n).le⟩

theorem eventually_mostly_of_keeps {T : Type} {l : Filter T} {G : T → Set (ℕ+ × O.L.Place)} {n}
    (h : ∀ c : Fin (n + 1) → ℕ+, (Points.Spread fun a => Z.real (Real.log (c a))) →
      ∃ s : Finset (CoverTest N), ∃ η > 0, ∀ θ₀ > 0, ∀ᶠ θ in l, ∀ e v, KeepsAt s η θ₀ e v → ∃ a, (e * c a, v) ∈ G θ) (p : 0 < δ) :
    ∀ᶠ θ in l, Mostly (placesOf (ellDiv O.W)) 8 δ (G θ) := by
  have := (placeLaw_ellDiv O.W).isProbability
  refine eventually_mostly (n := n) (fun c inj d q => ?_) p
  obtain ⟨s, η, z, h⟩ := h (8 ^ c ·) fun a b ne => by
    have l : (1 : ℝ) ≤ |(c a - c b : ℝ)| := Nat.pairwise_one_le_dist (inj.ne ne)
    have k : 2 < Real.log 8 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    simpa [← sub_mul] using (k.trans_le (le_abs_self _)).trans_le (le_mul_of_one_le_left (abs_nonneg _) l)
  obtain ⟨θ₀, pos, small⟩ := ((eventually_gt_atTop 0).and (eventually_keepsAt s z q)).exists
  exact (h θ₀ pos).mono fun θ h e => le_trans (measure_mono fun v n k => (h e v k).elim n) (small e)

variable (𝓔 : Enlargement N k K)

@[reducible] def Joint.pair {v} {A : FieldAt O.W _ v} (J : Joint A 𝓔.base) (e : ℕ+) : Pair 𝓔 :=
  ⟨J.K, (J.point.toPPoint ⊤).comp (N.act (Z.real (Real.log e))).toPPoint fun _ _ _ _ => trivial, J.const,
    fun n => (congrArg (J.point ·) (N.act.const _ n)).trans (J.base n).symm⟩

theorem Joint.pair_act {v} {A : FieldAt O.W _ v} (J : Joint A 𝓔.base) (e c : ℕ+) (b : N.field B) :
    (J.pair 𝓔 e).old (N.act (Z.real (Real.log c)) B) = (J.pair 𝓔 (e * c)).old B := congrArg (J.point ·) <| by
  change N.act _ (N.act _ B) = N.act _ B
  rw [← N.act.mul_apply _ _ b, ← Z.real_add, add_comm, ← Real.log_mul] <;> simp

variable {P : Set O.L.Place} {A : ∀ v : P, FieldAt O.W (hyperfilter ℕ) v} (J : ∀ v, Joint (A v) 𝓔.base)

theorem mostly_excess_joint_lt_add (b : N.field B) (X : k.Sub ι) (e : 0 < ε) (p : 0 < δ) : Mostly (placesOf (ellDiv O.W)) 8 δ
    {x | ∀ m, exc (((J ⟨x.2, m⟩).pair 𝓔 x.1).old B) ((J _).const X) < exc (𝓔.old B) (𝓔.const X) + ε} := by
  obtain ⟨n, h⟩ := exists_near_of_keeps 𝓔 b X e abs_one
  refine eventually_const.1 (eventually_mostly_of_keeps (N := N) (l := pure ()) (n := n) (fun c spread => ?_) p)
  refine (h _ spread).imp fun s => .imp fun η => .imp_right fun h θ p => .of_forall fun _ e v keeps => ?_
  by_cases m : v ∈ P
  swap; · exact ⟨0, fun k => (m k).elim⟩
  have q : 0 < θ * e := mul_pos p (mod_cast e.2)
  refine (h ((J ⟨v, m⟩).pair 𝓔 e) fun t k => (keeps t k).trans (((J ⟨v, m⟩).test_point _ _ q).ge.trans (test_le_rk_map _ _ q))).imp fun a l _ => ?_
  rwa [Joint.pair_act 𝓔 _ _ _ b, one_mul, sub_lt_iff_lt_add'] at l

theorem exists_mostly_lt_excMod (b : N.field B) (X : k.Sub ι) (e : 0 < ε) (p : 0 < δ) : ∃ θ : Set.Ioi (0 : ℝ), Mostly (placesOf (ellDiv O.W)) 8 δ
    {x | ∀ m, exc (𝓔.old B) (𝓔.const X) - ε < excMod (θ * x.1) (((J ⟨x.2, m⟩).pair 𝓔 x.1).old B) ((J _).const X)} := by
  obtain ⟨n, h⟩ := exists_near_of_valued 𝓔 b X e
  simp only [Subtype.exists, exists_prop]
  refine ((eventually_gt_atTop 0).and (eventually_mostly_of_keeps (N := N) (n := n) (fun c spread => ?_) p)).exists
  refine (h _ spread).imp fun s => .imp fun η => .imp_right fun h θ₀ p => ?_
  filter_upwards [h θ₀ p, eventually_gt_atTop 0] with θ h pos e v keeps
  by_cases m : v ∈ P
  swap; · exact ⟨0, fun k => (m k).elim⟩
  have q : (0 : ℝ) < e := mod_cast e.2
  refine (h ((J ⟨v, m⟩).pair 𝓔 e) (J _).valued (J _).trivialValuation e q fun t k =>
    (keeps t k).trans ((J ⟨v, m⟩).test_point _ _ (mul_pos p q)).ge).imp fun a l _ => ?_
  rw [Joint.pair_act 𝓔 _ _ _ b] at l
  exact l.trans_le (excMod_le_excMod (mul_pos pos q) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (c a).2)) pos.le) le_rfl le_rfl)

end SteinbergForms.GroundFieldExtension
