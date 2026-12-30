import Gln.GaussianModel.RankTwo.Points.RandomPoints.ConstantOnRows
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.Main

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology ValuedField Real Points
open Blocks (MeanLE)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ Θ' q ε : ℝ}

theorem eventually_rowGap_le (F : Far W) (Y : Rules W) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 1, ∀ m, ∀ Θ > 0, ∀ Θ' ≥ Θ, F.rowGap Y Θ (u * m) ≤ F.rowGap Y Θ' m + 2 * ε :=
  (eventually_near_member 1 (div_pos (pow_pos e 2) Y.C_pos)).mono fun u n m Θ o Θ' l => by
    have k z : distMod Θ (F.value Y z m) (F.value Y z (u * m)) ≤ ε := (distMod_le_dist _ _).trans <| F.dist_member_le Y e.le <|
      .of_forall fun i => by simpa [Member.problem, mul_assoc] using n (m.problem (far (F.p i) (z i)))
    rw [F.rowGap_eq, F.rowGap_eq]
    refine (Weight.mono _ (fun a => ?_) (F.bdd_distMod o) ((F.bdd_distMod (o.trans_le l)).add (.const (2 * ε)))).trans_eq ((Weight.map_add ..).trans (congrArg _ (by simp)))
    generalize F.point _ _ a.2.2.1 = z, F.point _ _ a.2.2.2 = z'
    have a := k z; have b := k z'; grw [← distMod_mono _ _ l]; simp only [distMod_eq_dist _ _ o] at a b ⊢
    rw [dist_comm] at a; grw [dist_triangle4 _ (redMod Θ (F.value Y z m)) (redMod Θ (F.value Y z' m)), a, b]; linarith

def expo : ℕ := 4 * (datum.d + 2)

variable (Y : Coordinate W)

theorem typical_tendsto (o : 0 < q) : ∀ᶠ F in typicalFar W, Tendsto (fun n : ℕ => F.rowGap Y.toRules (1 / n ^ (expo + 4)) (.of (q / n ^ (expo + 5)) q)) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := dyadic_localEx (nonempty_smallNumbers W).some (scattered Y)
  have := one_half_pos.trans_le (Problem.half_le_log_size 1)
  let c := log (size 1) + (expo + 5)
  obtain ⟨N, k⟩ := eventually_atTop.1 <|
    show ∀ᶠ n : ℕ in atTop, MeanLE (Far.rowGap · Y.toRules (1 / n ^ (expo + 4)) (.of (q / n ^ (expo + 5)) q)) (6 * classDeg * (C + 4 * (6 * Y.C * c + 3)) * (1 / n ^ 2)) by
    filter_upwards [eventually_gt_atTop 1, (((tendsto_pow_atTop (n := expo) (by simp [expo])).comp tendsto_natCast_atTop_atTop).const_mul_atTop (r := q * c)
      (by positivity)).eventually_ge_atTop 1] with n p (deep : 1 ≤ q * c * n ^ expo)
    have one : (1 : ℝ) < n := mod_cast p
    have r : 0 < q / n ^ (expo + 5) := by positivity
    refine (meanLE_rowGap _ (δ := 1 / n ^ 2) (θ := q * c / n ^ 4) ?_ (by positivity) (by rw [pow_add]; field_simp; linarith) (by positivity)
      (h (.of (q / n ^ (expo + 5)) q) (n ^ 4) _ (by positivity) ?_)).mono (fun _ => le_rfl) (le_of_eq ?_) <;>
      simp only [Member.skew, Member.of_zero r, Member.of_one o, Member.of_g, Nat.cast_pow]
    · exact div_lt_self o (one_lt_pow₀ one (by simp))
    · grw [div_div_cancel_left' o.ne', log_inv, abs_neg, log_pow, abs_of_nonneg (by positivity), log_le_self n.cast_nonneg]
      rw [← pow_mul, ← expo, pow_add]; field_simp; push_cast [c]; nlinarith
    field_simp
  exact (MeanLE.summable (fun n => k (n + (N + 1)) (by omega)) (((summable_nat_add_iff _).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left _)
    fun _ F => (F.rowGap_eq _).ge.trans' (Weight.nonneg _ (fun _ => distMod_nonneg _ _) (F.bdd_distMod (by positivity)))).mono fun _ s =>
      (tendsto_add_atTop_iff_nat (N + 1)).1 s.tendsto_atTop_zero

theorem typical_deep : ∀ᶠ F in typicalFar W, ∀ C > 0, ∀ η : ℝ → ℝ, (∀ δ > 0, 0 < η δ ∧ ContinuousAt η δ) →
    ∀ᶠ s in Grid.smallSkew, F.rowGap Y.toRules (C / s.2) (skew s.1 s.2).mirror ≤ η s.1 := by
  filter_upwards [eventually_countable_forall.2 fun q : {q : ℚ // (0 : ℝ) < q} => typical_tendsto Y q.2] with F h C c η e
  refine eventually_bind.2 <| eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => ?_
  obtain ⟨e, cont⟩ := e δ d
  have p : 0 < η δ / 6 := by positivity
  have near : Tendsto (fun x : ℝ × ℝ => Member.of (x.1 * x.2 ^ (expo + 5)) x.1) (𝓝 (1, 1)) (𝓝 1) := by
    rw [nhds_induced, tendsto_comap_iff]
    refine .prodMk_nhds (by simp) (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      convert ContinuousAt.tendsto _ using 2 <;> simp [Member.of] <;> unfold Leg.real <;> fun_prop (disch := simp)
  obtain ⟨U, u, V, v, k⟩ := mem_nhds_prod_iff.1 (near (eventually_rowGap_le F Y.toRules p))
  obtain ⟨q, o, m⟩ := Rat.denseRange_cast.mem_nhds ((lt_mem_nhds d).and
    ((continuousAt_const (y := δ) |>.div continuousAt_id d.ne').eventually (p := (U ∈ 𝓝 ·)) (by simpa [d.ne'])))
  have root := tendsto_rpow_atTop (y := ((expo + 5 : ℕ) : ℝ)⁻¹) (by positivity)
  filter_upwards [(((tendsto_id.div_const (q : ℝ)).eventually_mem m).and ((lt_mem_nhds d).and (cont.eventually_const_lt (half_lt_self e)))).prod_inl _,
    (eventually_gt_atTop 0).prod_inr _,
    (root.eventually ((tendsto_nat_floor_div_atTop.eventually_mem v).and (tendsto_nat_floor_atTop.eventually
      (((h ⟨q, o⟩).eventually_le_const p).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop C))))).prod_inr _] with ⟨δ', ρ⟩ ⟨u, pos, big⟩ r ⟨v, small, late⟩
  obtain ⟨t, z, rfl⟩ : ∃ t > 0, t ^ (expo + 5) = ρ := ⟨_, rpow_pos_of_pos r _, rpow_inv_natCast_pow r.le (by simp)⟩
  simp only [pow_rpow_inv_natCast z.le (show expo + 5 ≠ 0 by simp)] at v small late big pos ⊢
  have le := Nat.floor_le z.le; have n := c.trans_le late
  have k := k (Set.mk_mem_prod u v) (.of (q / ⌊t⌋₊ ^ (expo + 5)) q) (C / t ^ (expo + 5)) (by positivity) (1 / ⌊t⌋₊ ^ (expo + 4))
    ((div_le_div₀ n.le late (by positivity) (pow_le_pow_left₀ n.le le (expo + 5))).trans_eq (by field_simp; ring))
  refine le_trans (le_of_eq (congrArg _ ?_)) (k.trans (by linarith))
  ext : 1; simp
  simp (disch := positivity) only [funext_iff, Fin.forall_fin_two, Member.mirror_of, Member.mul_leg, Member.of_leg_zero, Member.of_leg_one, ← Leg.real_mul, id]
  rw [div_pow]; constructor <;> field_simp

end RankTwoForms.Congruence.Fibre.Lines.Thin
