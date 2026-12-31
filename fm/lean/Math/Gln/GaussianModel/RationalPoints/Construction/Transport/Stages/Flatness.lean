import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.InstabilityLimit
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Discriminant

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Topology Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {q : Form (Fin 2 → e.ideal)}

theorem tendsto_variance (x) : Tendsto (fun n => ∑ m, S.weight n m * (S.seat n m).variance x) atTop (𝓝 0) := by
  obtain ⟨q, p⟩ := Form.exists_posDef (Fin 2 → e.ideal)
  obtain ⟨P, positive⟩ := Mixture.exists_positive (Fin 2 → e.ideal)
  obtain ⟨K, -, h⟩ := Cut.restriction p positive
  refine tendsto_order.2 ⟨fun a l => .of_forall fun n => l.trans_le (by unfold PackedEnsembleMember.variance; positivity), fun a l => ?_⟩
  obtain ⟨ε, pos, l⟩ := exists_pos_mul_lt l (K * q x ^ 2)
  filter_upwards [S.eventually_discr p pos, (S.tendsto_warmth P).eventually_le_const pos] with n d w
  linarith [h (w := fun m => S.weight n m) (fun _ => by simp) (fun m => (S.seat n m).family_controls.2) pos.le w d x]

theorem eventually_small (p : q.PosDef) : ∀ᶠ n in atTop, (S.cover n).Small q := by
  obtain ⟨K, -, h⟩ := Cut.restriction p (exists_gauge e).choose_spec.choose_spec.1
  obtain ⟨ε, pos, l⟩ := exists_pos_mul_lt one_pos K
  filter_upwards [S.eventually_discr p pos, S.eventually_discr p one_pos,
    (tendsto_finsetSum (gauge e).support fun x _ => (S.tendsto_variance x).const_mul (gauge e x : ℝ)).eventually_le_const (u := ε) (by simpa)] with n d d' w
  choose I le controls using fun m => (S.seat n m).fibre_controls.2
  refine ⟨fun x => (h (S.cover n).nonneg controls pos.le (le_trans ?_ w) (by simpa only [cancel] using d) x).trans (mul_le_of_le_one_left (sq_nonneg _) l.le),
    by simpa only [Flat.Ensemble.disc, PackedEnsembleMember.disc_member, cancel, one_mul] using d'⟩
  refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (le m) ((S.cover n).nonneg m)).trans_eq ?_
  simp only [cancel]
  simp only [Mixture.eval_eq, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..)

theorem eventually_good : ∃ g, ∀ q : Form (Fin 2 → e.ideal), q.PosDef →
    ∀ᶠ n in hyperfilter ℕ, (S.cover n).Good S.sites q ∧ (S.cover n).size ≤ 1 ∧ (S.cover n).Moments g := by
  have pos n (j : S.J n) : 0 ≤ S.weight n j.1 * (S.seat n j.1).chain.rank j.2 := mul_nonneg (NNReal.coe_nonneg _) (Chain.rank_nonneg ..)
  obtain ⟨g, four⟩ := exists_sum_four (fun n j => (S.near n j).1) pos fun x => by
    simpa only [Even.pow_abs (n := 4) (by decide), Directions.sum_ev_inl, probeDirections_eval] using S.moments_near ((dirs e _).ev (.inl x)) 4
  refine ⟨g, fun q p => Nat.hyperfilter_le_atTop ?_⟩
  filter_upwards [S.eventually_small p,
    eventually_sum_sq (fun n j => ((S.seat n j.1).chern j.2 - S.near n j).1) pos (fun x => S.tendsto_near ((dirs e _).ev (.inl x))) p] with n small near
  exact ⟨⟨small, fun m => ⟨(S.seat n m).regular.1, fun x v => ((S.seat n m).regular.2 x v).symm⟩, S.on_member n, fun x => S.centre_of (near x)⟩,
    (S.size_cover n).le, S.moments_of (four n)⟩

theorem isFlat : S.stages.IsFlat (hyperfilter ℕ) 1 :=
  ⟨by simp only [S.size_eq, tendsto_const_nhds],
    S.eventually_good.imp fun _ h q p => (h q p).mono fun n h => ⟨S.cover n, h.1, ENNReal.ofReal_le_one.2 h.2.1, h.2.2⟩⟩

end GaussianFoundations.Points.Construction.Transport.Scene
