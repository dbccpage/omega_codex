import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.SkewFibreDensity
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.NormsToMeans

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι α : Type} [Finite ι] {ε s t j : ℝ}

theorem tendsto_len_inf (M X Z : K.Mod ι) (w : M ≲ Z := by within) : Tendsto (fun J => len (M ⊓ (X ⊔ ball J)) Z) atTop (𝓝 (len (M ⊓ X) Z)) := by
  have e (W) : len (M ⊓ W) Z = len M (Z ⊓ M) - len M (Z ⊓ M ⊔ W) := by
    rw [← len_split W (inf_le_right : Z ⊓ M ≤ M), len_inf_of_le inf_le_left]; ring
  simp only [e, ← sup_assoc]
  exact (tendsto_len_sup_ball M (Z ⊓ M ⊔ X)).const_sub _

theorem eventually_len_le (S : Finset α) (I : α → K.Sub ι) {M : K.Mod ι} (w : M ≲ ball 0) (h : M ⊓ sub (S.inf I) ≤ ball t) (p : 0 < ε) :
    ∀ᶠ J in atTop, len (M ⊓ S.inf fun b => sub (I b) ⊔ ball J) (ball t) ≤ ε := by
  induction S using Finset.cons_induction generalizing M ε with
  | empty => exact .of_forall fun _ => (len_of_le (by simpa using h)).trans_le p.le
  | cons b S _ ih =>
    obtain ⟨s, l, st⟩ := ((ih (M := M ⊓ sub (I b)) (by within) (by simpa [inf_assoc] using h) (half_pos p)).and (eventually_ge_atTop t)).exists
    filter_upwards [eventually_ge_atTop s, (tendsto_len_inf M (sub (I b)) (ball s ⊔ M ⊓ sub (I b))).eventually_le_const
      ((len_of_le le_sup_right).trans_lt (half_pos p))] with J sJ x
    have up : (S.inf fun b => sub (I b) ⊔ ball J) ≤ S.inf fun b => sub (I b) ⊔ ball s := Finset.inf_mono_fun fun _ _ => by gcongr
    have lo : ball s ≤ S.inf fun b => sub (I b) ⊔ ball s := Finset.le_inf fun _ _ => le_sup_right
    generalize (S.inf fun b => sub (I b) ⊔ ball s) = P at *
    rw [Finset.inf_cons, ← inf_assoc]
    grw [up, len_triangle _ ((ball s ⊔ M ⊓ sub (I b)) ⊓ P) _, len_inf_right _ _ _, x, sup_inf_assoc_of_le _ lo, sup_comm, len_sup_of_le (ball_le_ball st), l, add_halves]

variable [SteinbergRankThree.Datum] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {r : Fin 2 → Fin n → ℝ} {D : Divisor n} {a : Y.Pt → Bop K}

theorem exists_share (v : Y.Vertex) (h : a ∈ Y.forms D) (l : s < v.rank a) : ∃ θ > 0, s ≤ share v θ a := by
  obtain ⟨g, o⟩ := Y.exists_off Y.countable h
  rw [← v.rank_perm g, Frames.List.rank, ← v.rank_value (Y.perm_mem g h) o] at l
  obtain ⟨θ, p, x⟩ := ((eventually_gt_atTop 0).and (((continuous_rk.tendsto _).comp (tendsto_lead_red (v.value (g • a)).lattice)).eventually_const_le
    (by simpa [Bop.rank] using l))).exists
  have y := ((mul_rk_lead_le _ (lt_add_one θ).le).trans_eq (v.lenIn_value _ _ (Y.perm_mem g h) o)).trans ((v.length_perm g).trans_le (length_le v a (lt_add_one θ).le))
  exact ⟨θ + 1, by positivity, x.trans (by simpa using y)⟩

variable [n.AtLeastTwo]

theorem le_atFlag (b D) (p : 0 ≤ j) (q : 0 < s) (l : r ≤ level (pole n) fun _ => j) :
    (T.vertex b r).lattice D ≤ sub (Y.atFlag D (fun _ => s) b) ⊔ twist (-(2 * n * s * j)) ((T.vertex b 0).lattice D) := by
  have side (k u) : (T.vertex b (level (pole n) (u + Pi.single k j))).lattice D ≤
      sub (Y.atFlag D (fun _ => s) b) ⊔ twist (-(n * s * j)) ((T.vertex b (level (pole n) u)).lattice D) := by
    rw [level_add]
    refine (le_parts T b _ k D _ p q.le q).trans (sup_le_sup (sub_le_sub_iff_le.2 (Finset.le_sup_of_le (Finset.mem_univ k) le_rfl)) (twist_le_twist ?_ le_rfl))
    simp [Finset.card_compl, Nat.cast_sub NeZero.one_le, sub_mul]
  rw [show (fun _ : Fin 2 => j) = 0 + Pi.single 0 j + Pi.single 1 j by ext k; fin_cases k <;> simp] at l
  grw [(le_of_le T b l).lattice, side, side]
  simp [two_mul, add_mul]

variable {T} in
theorem _root_.SteinbergForms.Filling.Fibre.Toric.Ergodic.flags (E : T.Ergodic) (dense : ∀ δ > 0, Y.DenseFlags δ) : T.Flags := fun w a m ε ε0 => by
  by_contra! bad
  obtain ⟨κ, R⟩ := exists_rate (half_pos ε0)
  have κ0 := R.rate_pos
  have n0 := NeZero.pos n
  obtain ⟨B, B0, wide⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (w k))).exists
  replace m := Y.forms_mono (b := .poles n fun _ => B) (by simp only [Divisor.poles_apply]; gcongr; apply wide) m
  have ample : (Divisor.poles n fun _ => B).Ample := fun _ => by simpa
  have height {b r} (f : ∀ k, b • Wall.pole n k = .pole n k) (z : ∀ k, r k (pole n k) = 0) (w) : (T.vertex b r).height (.poles n w) = 0 := by
    rw [Divisor.poles_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [height_single, ← f, ht_basis, z, mul_zero]
  obtain ⟨t, t0, int⟩ := ((eventually_ge_atTop 0).and (Y.gauss.eventually_integral m)).exists
  obtain ⟨θ, θ0, gauss⟩ := exists_share Y.gauss (s := Y.gauss.rank a - ε / 2) int.mem (by simpa)
  obtain ⟨S, fix, clear⟩ := dense (κ * ε / (8 * n * B)) (by positivity)
  obtain ⟨k, k0, many⟩ := R.exists_power E S
  replace clear := clear ((k + 1) * B)
  replace clear := (congrArg (fun F => S.inf (Y.atFlag F _) = ⊥)
    (by rw [← map_nsmul]; congr; ext; simp : Divisor.poles n (fun _ => ((k + 1) * B : ℕ)) = (k + 1) • .poles n fun _ => B)).mp clear
  replace many := fun r Θ => many (r := r) (Θ := Θ) ample int (T.vertex_zero ▸ height (by simp) (fun _ => rfl) _) θ0 (by
    obtain ⟨j, r, -, -, -, l⟩ := (bad 1 (by simp)).exists
    linarith [((T.vertex 1 r).length_nonneg _ _ _).trans_lt l])
  generalize (k + 1) • Divisor.poles n (fun _ => B) = F at many clear
  have bdd := Y.gauss.bounded F
  obtain ⟨η, η0, few⟩ := exists_between (by have := Y.rk_frame_pos ample; positivity : 0 < rk (Y.frame (.poles n fun _ => B)) * (ε / 2) ^ k / 4)
  set s := ((k + 1) * B : ℕ) * (κ * ε / (8 * n * B)) with hs
  obtain ⟨J, deep⟩ := (eventually_len_le S _ (t := 4 * k * θ + 1) bdd (inf_le_of_right_le ((sub_eq_bot.2 clear).trans_le bot_le)) η0).exists
  have (b) (h : b ∈ S) : ∃ j > 0, ∃ r, 0 ≤ r ∧ (∀ k, r k (pole n k) = 0) ∧ (T.vertex b r).length (ε * j) (ε * j + 1) a < Y.gauss.rank a - ε ∧
      twist (k * κ * (ε * j)) ((T.vertex b r).lattice F) ≤ sub (Y.atFlag F (fun _ => s) b) ⊔ ball J := by
    obtain ⟨c, l⟩ := within_ball_iff.1 ((T.vertex b 0).bounded F)
    obtain ⟨j, ⟨r, p, z, le, lt⟩, j0, big⟩ := ((bad b (mem_fixers.1 (fix b h)).2).and_eventually ((eventually_gt_atTop 0).and
      ((tendsto_id.const_mul_atTop (by positivity : 0 < κ * ε / 2)).eventually_ge_atTop (J - c)))).exists
    refine ⟨j, j0, r, p, z, lt, ?_⟩
    grw [le_atFlag T b F j0.le (by positivity : 0 < s) fun k i => ?_, l]
    · simp only [Hom.map_sup, twist_sub, twist_ball]
      refine sup_le_sup_left (ball_le_ball ?_) _
      rw [show 2 * n * s = (k + 1) * κ * ε / 4 by rw [hs]; push_cast; field_simp; ring]
      linarith [show _ ≤ _ * j from big, mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 k0) (by positivity : 0 ≤ κ * ε * j)]
    · unfold level; split
      exacts [by simp [*], (Real.le_norm_self _).trans (((norm_le_pi_norm (r k) i).trans (norm_le_pi_norm r k)).trans le)]
  choose! j j0 r p z lt le using this
  refine few.not_ge ((many r (ε * j ·) fun b h => ⟨gauss_le T (fix b h).1 (p b h), height (mem_fixers.1 (fix b h)).2 (z b h) _, mul_pos ε0 (j0 b h), ?_⟩).trans (le_trans ?_ deep))
  · have : share (T.vertex b (r b)) (ε * j b) (pw t * a) ≤ share (T.vertex b (r b)) (ε * j b) a :=
      Weight.mono' _ (bdd_count ..) (bdd_count ..) fun y => (Bop.Deep.power t).count_mul_left (a y)
    linarith [lt b h, le_length (T.vertex b (r b)) a (lt_add_one (ε * j b)).le]
  have l : smallAt T F S r (fun b => k * κ * (ε * j b)) ≤ _ := inf_le_inf_left _ (Finset.inf_mono_fun le)
  generalize smallAt T F S r _ = N at l
  have := mul_gens_le_len N (twist 1 (twist (4 * k * θ) (Y.gauss.lattice F))) zero_le_one
  rw [gens_twist, one_mul] at this
  grw [this, twist_twist, ← l, Y.gauss_lattice, twist_lat, inf_comm, len_inf_of_le (l.trans (inf_le_of_left_le (Y.gauss.lattice_le_sub F))), add_comm]

end SteinbergForms.Cover.Flags
