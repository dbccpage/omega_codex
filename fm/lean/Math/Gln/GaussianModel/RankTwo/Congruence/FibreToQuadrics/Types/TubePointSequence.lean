import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Leaves
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.MemberContinuity
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Radii
import Gln.GaussianModel.RankTwo.Leaf.Tube.TubePointValue
import Gln.GaussianModel.RankTwo.Leaf.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ProportionsAndHulls
import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Lattices Leaf Leaf.Column RankTwoForms.Congruence.Rows
open RankTwoForms.Integers (Model)

theorem bdd_distMod {K : Lin} [Tensor K] [ValuedField K] {P : Type} {θ} (p : 0 < θ) (A B : P → K.Sub Unit) : Bdd fun z => distMod θ (A z) (B z) :=
  .of_le (g := fun z => dist (A z) (B z)) (fun _ => distMod_nonneg ..) fun _ => distMod_le_dist ..

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} (𝓜 : Model S Y Φ)

abbrev reductionPointAt (x : 𝓜.good) : Galois.Point L (𝓜.reduction x).K := (𝓜.reduction x).world

abbrev nearMember (σ : Leg) (m : Member) : Marked 𝓜.leaf := 𝓜.member (m.mirror * .ofLegs 1 σ)

def dishonest (x : 𝓜.good) (w : Weight (G × Pt)) (σ σ' : Leg) (θ : ℝ) (m : Member) : ℝ :=
  w fun z => distMod θ (reductionPointAt 𝓜 x (Y.member ⟨z.1, σ', 1, 0⟩ m)) ((𝓜.reduction x).place.tube (nearMember 𝓜 σ m) z)

theorem sharp_nearMember (H σ m) : (nearMember 𝓜 σ m).Sharp H fun _ => m.scale 1 := by
  simpa using (𝓜.degree_member (m.mirror * .ofLegs 1 σ)).sharp H

theorem eventually_dishonest_le (m : Member) {θ κ ε : ℝ} (p : 0 < θ) (q : 0 < κ) (e : 0 < ε) : ∀ᶠ σ in atTop, ∀ (x H) (O : Origin (𝓜.reduction x).place)
    (T : Sheets H O) (ρ : ℚ) (𝒰 : Ultrafilter ℝ), O.Linked → (𝒰 : Filter ℝ) ≤ atTop → T.critical + κ ≤ ρ → dishonest 𝓜 x (tubes 𝒰 (T.point ρ)) (.real σ) (.real σ) θ m ≤ ε := by
  obtain ⟨n, honest, n0⟩ := ((Tube.tube_value_dist_le (m.scale 1) p q (half_pos e)).and (eventually_ge_atTop 1)).exists
  filter_upwards [𝓜.steady m.mirror n _ (half_pos e), eventually_gt_atTop 0] with σ steady σ0 x H O T ρ 𝒰 link u le
  obtain ⟨β, -, small, honest⟩ := honest T _ ρ link (sharp_nearMember 𝓜 H (.real σ) m) le
  have ⟨_, s⟩ := small.exists
  have b := s.bdd
  rw [← add_halves ε]
  refine le_trans ?_ (add_le_add (steady.mean_le u) (le_of_tendsto (tendsto_mean u β s.measurable) (u (small.mono fun _ s => s.le))))
  rw [dishonest, Weight.prod_apply, ← Weight.map_add]
  refine Weight.mono _ (fun g => ?_) (Weight.bdd_apply _ (bdd_distMod p ..))
  have known : 𝓜.known (Y.member ⟨g, .real σ, 1, 0⟩ m) := 𝓜.known_val _ ..
  have eq : reductionPointAt 𝓜 x (Y.member ⟨g, .real σ, 1, 0⟩ m) = (𝓜.reduction x).place.emb (𝓜.down (𝓜.honest (Y.member ⟨g, .real σ, 1, 0⟩ m))) := by
    rw [← (𝓜.reduction x).point_up, 𝓜.up_eq_red_lim_const known, (𝓜.reduction x).point_old]
  dsimp only
  grw [honest g (reductionPointAt 𝓜 x (Y.member ⟨g, .real σ, 1, 0⟩ m)) ((reductionPointAt 𝓜 x).on (On.compl (Y.on _) (𝓜.sites_member m ▸ (𝓜.member m).disjoint))), div_le_self dist_nonneg (mod_cast n0), eq,
    show Y.member ⟨g, 1, 1, 0⟩ (m.mirror * .of 1 σ).mirror = Y.member ⟨g, .real σ, 1, 0⟩ m by simp [Rules.member, Member.problem, σ0],
    ← (𝓜.reduction x).place.emb.dist_eq, dist_comm]
  simp [nearMember, Member.of, Member.ofLegs]

theorem dishonest_le_add (m : Member) (a : Leg) {ε : ℝ} (e : 0 < ε) : ∀ᶠ u in 𝓝 (m * .ofLegs a 1), ∀ᶠ t in 𝓝 (a, a), ∀ (x) (w : Weight _) [w.IsMean] (σ) {θ θ' : ℝ},
    0 < θ → θ ≤ θ' → dishonest 𝓜 x w (t.1 * σ) (t.2 * σ) θ m ≤ dishonest 𝓜 x w σ σ θ' u + 2 * ε := by
  have c := (continuous_mul_ofLegs m).comp (.prodMk_left 1)
  filter_upwards [(eventually_dist_member Y.toRules _ e).curry_nhds, (continuous_mirror.tendsto _).eventually
    (eventually_dist_member Y.toRules _ e).curry_nhds] with u h k
  filter_upwards [(((continuous_mirror.comp c).tendsto a).eventually k).prod_nhds ((c.tendsto a).eventually h)] with t ⟨k, h⟩ x w _ σ θ θ' θ0 le
  have p := θ0.trans_le le
  rw [dishonest, dishonest, show 2 * ε = w fun _ => 2 * ε by simp, ← Weight.map_add]
  refine w.mono (fun z => ?_) (bdd_distMod θ0 ..) (.add (bdd_distMod p ..) (by fun_prop))
  have near := 𝓜.dist_member (m := u.mirror * .ofLegs 1 σ) (m' := m.mirror * .ofLegs 1 (t.1 * σ)) (ω := ε) (.of_forall fun q z => by
    simpa [Rules.member, Member.problem, Problem.scale, mul_assoc] using k ((far q z).scale 1 σ)) z.1 z.2
  replace h : dist (Y.member ⟨z.1, t.2 * σ, 1, 0⟩ m) (Y.member ⟨z.1, σ, 1, 0⟩ u) ≤ ε := by
    rw [dist_comm]; simpa [Rules.member, Member.problem, Problem.scale, mul_assoc] using h ⟨z.1, σ, 1, 0⟩
  grw [le, distMod_triangle _ (reductionPointAt 𝓜 x (Y.member ⟨z.1, σ, 1, 0⟩ u)), distMod_le_dist, (reductionPointAt 𝓜 x).dist_le, h,
    distMod_triangle _ ((𝓜.reduction x).place.tube (nearMember 𝓜 σ u) z), distMod_le_dist (Place.tube ..)]
  simp only [Place.tube, Emb.dist_eq]; linarith

structure Visit (F : Far W) (σ : F.I → Leg) where
  x : F.I → 𝓜.good
  x_eq : ∀ᶠ i in F.𝒰, (x i).1 = (F.p i, F.v i)
  H : Leaf.Heights 𝓜.leaf.toFunctions
  O (i) : Origin (𝓜.reduction (x i)).place
  linked (i) : (O i).Linked
  sheets (i) : Sheets H (O i)
  ρ : F.I → ℚ
  inside (i) : (sheets i).critical < ρ i
  tendsto : Tendsto (fun i => ρ i - (sheets i).critical) F.𝒰 (𝓝 0)
  deep : ∀ᶠ i in F.𝒰, 0 ≤ ρ i ∧ 1 ≤ (ρ i - (sheets i).critical) * √(F.p i : ℕ)
  radii : F.I → Ultrafilter ℝ
  passes : Passes Y.toRules F radii
  honest (m) {θ} : 0 < θ → Tendsto (fun i => dishonest 𝓜 (x i) (tubes (radii i) ((sheets i).point (ρ i))) (σ i) (F.p i).leg θ m) F.𝒰 (𝓝 0)

theorem typical_visit : ∀ᶠ F in typicalFar W, ∀ σ : F.I → Leg, Tendsto (fun i => σ i / (F.p i).leg) F.𝒰 (𝓝 1) →
    Nonempty (Visit 𝓜 F σ) := by
  obtain ⟨H, links, sheets⟩ := exists_sheets 𝓜.leaf
  filter_upwards [𝓜.liouville, Rows.typical_passes Y, 𝓜.typical_good] with F liouville ⟨𝒰, passes⟩ good σ ratio
  obtain ⟨x, eq⟩ := (good.mono fun i g => (⟨⟨_, g⟩, rfl⟩ : ∃ x : 𝓜.good, x.1 = (F.p i, F.v i))).choice
  obtain ⟨T, critical⟩ := sheets (fun i => (𝓜.reduction (x i)).place) F.𝒰 (liouville x eq)
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq Member
  obtain ⟨t, turn⟩ := exists_tendsto_turn (𝒰 := F.𝒰) ⟨_, .of_forall fun i => (F.p i).norm_turn_le⟩
  replace turn : Tendsto (fun i => (F.p i).leg / .real (F.p i : ℕ)) F.𝒰 (𝓝 (.exp (0, t))) :=
    ((Leg.continuous_exp.tendsto _).comp (tendsto_const_nhds.prodMk_nhds turn)).congr fun i => by ext : 2 <;> simp
  have pos (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  obtain ⟨k, lim, slow⟩ := exists_slow fun k : ℕ => ((critical _ (pos k)).and ((Real.tendsto_sqrt_atTop.comp F.tendsto_real).eventually_ge_atTop (k + 1))).and <|
    F.tendsto_real.eventually ((Finset.Iic k).eventually_all.2 fun j _ => eventually_dishonest_le 𝓜 (u j) k.cast_add_one_pos (pos k) (pos k))
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp lim
  choose ρ lo hi using fun i => exists_rat_btwn (lt_add_of_pos_right ((T i).critical + 1 / (k i + 1)) (pos (k i)))
  replace slow := slow.mono fun i h => h _ le_rfl
  refine ⟨x, eq, H, _, fun _ => links.linked _, T, ρ, fun i => by linarith [lo i, pos (k i)],
    squeeze_zero (fun i => by linarith [lo i, pos (k i)]) (fun i => by dsimp; linarith [hi i]) (add_zero (0 : ℝ) ▸ zero.add zero), ?_, 𝒰, passes, fun m θ θ0 => ?_⟩
  · filter_upwards [slow] with i ⟨⟨a, b⟩, _⟩
    exact ⟨(Rat.cast_nonneg (K := ℝ)).1 (by linarith [lo i]), (one_div_mul_cancel (by positivity)).ge.trans (mul_le_mul (by linarith [lo i]) b (by positivity) (by linarith [lo i, pos (k i)]))⟩
  refine tendsto_order.2 ⟨fun a l => .of_forall fun i => l.trans_le (Weight.nonneg _ (fun _ => distMod_nonneg ..) (bdd_distMod θ0 ..)), fun ε e => ?_⟩
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨j, near⟩ := dense.mem_nhds (dishonest_le_add 𝓜 m (.exp (0, t)) e')
  filter_upwards [slow, ((one_mul (Leg.exp (0, t)) ▸ ratio.mul turn).prodMk_nhds turn).eventually near, lim.eventually_ge_atTop j, (tendsto_natCast_atTop_atTop.comp lim).eventually_ge_atTop θ, zero.eventually_lt_const e']
    with i slow near a b c
  have := near (x i) (tubes (𝒰 i) ((T i).point (ρ i))) (.real (F.p i : ℕ)) θ0 (b.trans (lt_add_one _).le)
  simp only [div_mul_div_cancel, div_mul_cancel, Function.comp] at this
  have le := slow.2 j (Finset.mem_Iic.2 a) _ _ _ (T i) _ _ (links.linked _) (passes.le i) (lo i).le
  dsimp at c; linarith

end RankTwoForms.Congruence
