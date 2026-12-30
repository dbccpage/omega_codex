import Gln.GaussianModel.RankTwo.Points.Ruled.FibreCuts
import Gln.GaussianModel.RankTwo.Points.Ruled.GenericCuts
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Points.Legs.UnitAction

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Real
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω}

theorem Sample.IsGeneric.fibreMeanExcess_twist {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w} (h : Q.IsGeneric w) (σ : Symmetry S) (C A) :
    (h.twist σ).fibreMeanExcess C A = h.fibreMeanExcess (σ.emb C) (σ.emb A) := by
  choose _ v using h.exists_vals
  rw [h.fibreMeanExcess_eq (v _) (v _), (h.twist σ).fibreMeanExcess_eq ((h.values_twist σ).2 (v _)) ((h.values_twist σ).2 (v _))]

namespace Ruled

theorem exists_expr {A : Ω.Sub Unit} (h : S.Formula A) : ∃ e : PointExpr S.const.lin Unit 1,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) w, Q.Values w (fnOver S f A) fun z => e.value f fun _ => Q.value z := by
  obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 h
  refine ⟨⟨e.α, fun a => ((e.g a).1, 0, (e.g a).2), S.const.toLin e.K, trivial⟩, fun Q w => Sample.values_of_tracks fun ε p => ?_⟩
  exact ⟨e, by simpa, .of_forall fun z => (dist_eq_zero.2 rfl).trans_lt p⟩

variable (S) in
def Isotropic (σ : Symmetry S) : Prop := σ = .mirror S ∨ ∃ t > 0, σ = .act S (.of t t)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} (s : Symmetries R)
include s

theorem invariant_formula {C A : Ω.Sub Unit} (c : S.Formula C) (a : S.Formula A) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f →
    ∀ (h : (F.sample R f).IsGeneric F.w) σ, Isotropic S σ → h.fibreMeanExcess (σ.emb C) (σ.emb A) = h.fibreMeanExcess C A := by
  obtain ⟨⟨c, x⟩, a, y⟩ := And.intro (exists_expr c) (exists_expr a)
  filter_upwards [s.typical (c.prod a)] with F s f e h σ i
  obtain ⟨T, t, b, same, eq⟩ : ∃ T : F.K.Sub (Unit ⊕ Unit) → ℝ, F.Statistic T ∧ Bdd T ∧ (∀ c X X', SameReducedTests c X X' → T X' = T X) ∧
      ∀ C A : F.K.Sub Unit, exc (ValuedField.red C) (ValuedField.red A) = T (C.prod A) :=
    ⟨_, ((Far.Statistic.rk_map_red (.fst + .snd)).prod (.rk_map_red .snd)).comp measurable_sub, by fun_prop,
      fun _ _ _ k => by simp only [k.rk_map_red], fun C A => by simp [exc, Lin.Sub.sup_eq_map]⟩
  rw [← h.fibreMeanExcess_twist, h.fibreMeanExcess_eq (x _ _) (y _ _), (h.twist σ).fibreMeanExcess_eq (x _ _) (y _ _)]
  suffices (F.w.pow 1 fun z => T (F.evalBy Y.toRules f (c.prod a) σ z)) = F.w.pow 1 fun z => T (F.eval Y.toRules f (c.prod a) z) by
    have k (z : F.Pt) : Fin.cons z Fin.elim0 = fun _ => z := funext (by simp)
    simpa only [eq, Weight.pow_succ_apply, Weight.pow_zero_apply, k, PointExpr.value_prod] using this
  obtain rfl | ⟨r, p, rfl⟩ := i
  · exact (s f e).mirror (fun _ t => t) t measurable_snd (b.comp _)
  · exact Weight.congr_ae _ ((s f e).scale.mono fun _ k => same _ _ _ (k r p)) (b.comp _) (b.comp _)

theorem invariant (C A : Ω.Sub Unit) {T : Type} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] [Nonempty T] {u : T → Member} (c : Continuous u) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → ∀ (h : (F.sample R f).IsGeneric F.w) σ,
    Isotropic S σ → ∀ r, h.fibreMeanExcess (σ.emb (S.act (u r) C)) (σ.emb (S.act (u r) A)) = h.fibreMeanExcess (S.act (u r) C) (S.act (u r) A) := by
  have (X : Ω.Sub Unit) := mem_closure_iff_seq_limit.1 ((Metric.mem_closure_iff (s := {X | S.Formula X})).2 fun _ => S.exists_formula X)
  choose X x t using this
  obtain ⟨d, dense⟩ := TopologicalSpace.exists_dense_seq T
  filter_upwards [eventually_countable_forall.2 fun q : ℕ × ℕ => invariant_formula s (x (S.act (u (d q.1)) C) q.2) (x (S.act (u (d q.1)) A) q.2)] with F k f e h σ i r
  have closed := isClosed_eq (h.continuous_fibreMeanExcess σ.emb.isometry.continuous.fst' σ.emb.isometry.continuous.snd')
    (h.continuous_fibreMeanExcess continuous_fst continuous_snd)
  replace k q := k q f e h σ i
  generalize h.fibreMeanExcess = φ at closed k
  exact dense.induction_on r (closed.preimage (((S.act.continuous C).comp c).prodMk ((S.act.continuous A).comp c))) fun q =>
    closed.mem_of_tendsto ((t _).prodMk_nhds (t _)) (.of_forall fun n => k (q, n))

theorem keeps {C A : Ω.Sub Unit} (c : S.const C) (i : Fin 2) {x} (lt : x < exc C A) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f →
    ∀ h : (F.sample R f).IsGeneric F.w, (F.sample R f).KeepsShares F.w →
      ∃ r, ∀ u : Member, u.g = 1 → r * u.scale i.rev ≤ u.scale i → x ≤ h.fibreMeanExcess (S.act u C) (S.act u A) := by
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  filter_upwards [invariant s C A continuous_id] with F inv f e h k
  obtain ⟨x', gap, lt⟩ := exists_between lt
  have near {C A} (c : S.const C) (lt : x' < exc C A) : ∀ᶠ r in atTop, x' ≤ h.fibreMeanExcess (S.act (.of 1 r) C) (S.act (.of 1 r) A) := by
    filter_upwards [k c A _ (sub_pos.2 lt)] with r k
    obtain ⟨a, v⟩ := (h.twist (.act S (.of 1 r))).exists_vals A
    exact (sub_sub_cancel ..).symm.trans_le ((k a v).trans_eq (((h.twist _).fibreMeanExcess_eq (Sample.values_of_const _ _ c) v).symm.trans (h.fibreMeanExcess_twist ..)))
  have far (v) : ∀ᶠ r in atTop, x' ≤ h.fibreMeanExcess (S.act (.axis i r 1) (S.act v C)) (S.act (.axis i r 1) (S.act v A)) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · filter_upwards [near (A := S.mirror (S.act v A)) (S.const_mirror (S.const_act v c)) (by simpa)] with y l
      have := inv f e h _ (.inl rfl) (v * .axis 0 y 1)
      simp only [id, S.act.mul_apply] at this
      rw [← this]; simpa [S.mirror_act, Member.axis, S.act.mul_apply] using l
    · exact near (S.const_act v c) (by simpa)
  obtain ⟨r, far⟩ : ∃ r, ∀ y ≥ r, ∀ t ∈ Set.univ.pi fun _ => Member.lowTurns,
      x ≤ h.fibreMeanExcess (S.act (.axis i y 1) (S.act (.ofTurns t) C)) (S.act (.axis i y 1) (S.act (.ofTurns t) A)) := by
    refine eventually_atTop.1 (eventually_prod_principal_iff.1 (Filter.prod_mono le_rfl principal_le_nhdsSet
      ((isCompact_univ_pi fun _ => Member.isCompact_lowTurns).mem_prod_nhdsSet_of_forall (s := {z | x ≤ h.fibreMeanExcess (S.act (.axis i z.1 1) (S.act (.ofTurns z.2) C))
        (S.act (.axis i z.1 1) (S.act (.ofTurns z.2) A))}) fun t _ => ?_)))
    have close (X : Ω.Sub Unit) := Metric.tendsto_nhds.1 (((S.act.continuous X).comp Member.continuous_ofTurns).tendsto t) _ (half_pos (sub_pos.2 gap))
    filter_upwards [(far (.ofTurns t)).prod_mk ((close C).and (close A))] with z ⟨l, a, b⟩
    replace l := l.trans (h.fibreMeanExcess_le _ _ (S.act (.axis i z.1 1) (S.act (.ofTurns z.2) C)) (S.act (.axis i z.1 1) (S.act (.ofTurns z.2) A)))
    simp only [(S.act (.axis i z.1 1)).isometry.dist_eq] at l
    rw [dist_comm] at a b; simp only [Function.comp] at a b; linarith
  refine ⟨r, fun u g l => ?_⟩
  have p := u.pos i.rev
  obtain ⟨t, small, same⟩ := R.toMembers.exists_ofTurns (ι := Unit) fun j => (u.leg j).log.2
  refine (far _ ((le_div_iff₀ p).2 l) t small).trans_eq ?_
  have eq : .ofTurns (fun j => (u.leg j).log.2) * Member.axis i (u.scale i / u.scale i.rev) 1 * .of (u.scale i.rev) (u.scale i.rev) = u :=
    Member.ext (by simp [g]) (funext fun j => by fin_cases i <;> fin_cases j <;> ext <;> simp [Member.axis, Member.scale, ← exp_sub, -Member.coe_leg])
  rw [← same, ← same, ← S.act.mul_apply, ← S.act.mul_apply]
  refine (inv f e h _ (.inr ⟨_, p, rfl⟩) _).symm.trans ?_
  simp only [Symmetry.act_emb, ← S.act.mul_apply, id, eq]

theorem reduces (i : Fin 2) (m : ℕ) (p : 0 < m) : ∀ᶠ n : ℕ in atTop, ∃ X d, ScaledDeg S X d ∧ d i ≤ n / m ∧ ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f →
    (F.sample R f).IsGeneric F.w → (F.sample R f).KeepsShares F.w → ∃ r, ∀ u : Member, u.g = 1 → r * u.scale i.rev ≤ u.scale i →
      ∃ M, (F.sample R f).IsLattice F.w (sysOver S f ((S.act u).sysMap X)) M ∧
        (M.map ValuedField.red).HasCut F.w (((F.sample R f).member u ^ n).map ValuedField.red) (2 ^ n / (m + 1)) X.rank (1 / m) := by
  filter_upwards [exists_cut S i (t := 1 / (m + 1)) (b := 1 / m) (η := 1 / (m + 1) * (1 / m)) (by positivity) (by gcongr; simp) (by positivity)]
  rintro n ⟨u, _, _, d, j, g, deg, le, long, ⟨J, C, N, A, knife, cut, rfl, rfl⟩, share⟩
  have ⟨const, _, pos⟩ := Sys.over_sys.1 deg.isOver
  simp only [Sys.rank_sys] at share
  refine ⟨_, _, deg.act u⁻¹, by simp only [Member.inv_scale, mul_inv_le_iff₀ (u.pos i)]; linear_combination le, ?_⟩
  filter_upwards [keeps s cut.const i (A := N ⊓ A) (share.trans_eq (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left cut.le]))] with F k f e h t
  obtain ⟨r, k⟩ := k f e h t
  refine ⟨r * u⁻¹.scale i.rev / u⁻¹.scale i, fun v a b => ?_⟩
  replace k := k (u⁻¹ * v) (by simp [a, g]) (by simpa [mul_comm] using skew_mul b)
  obtain ⟨M, x, y⟩ := (h.twist (.act S (u⁻¹ * v))).hasCut_fibre (ε := 1 / m) (fun l => (knife.copy l).trans fill_prod) cut const pos
    (by gcongr ?_ * _ * _; simpa [← div_eq_mul_inv, le_div_iff₀] using long) (k.trans_eq (h.fibreMeanExcess_twist (.act S _) ..).symm) (by positivity)
  exact ⟨M, by simpa [S.act.mul_apply] using (h.isLattice_twist _ deg.isOver).1 x,
    by simpa [Sample.member] using y.mono (t' := 2 ^ n / (m + 1)) (by linear_combination long) le_rfl⟩

end Ruled

theorem typical_ruled {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} (s : Symmetries R)
    {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.HasMembers Y] (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w → (F.sample R f).Ruled F.w := by
  choose n₀ X d deg le cut using fun i m p => eventually_atTop.1 (Ruled.reduces s i m p)
  simp only [← eventually_countable_forall] at cut
  filter_upwards [cut, typical_hasUnit Q same, typical_preservesLatticeTests R] with F k ⟨_, u⟩ t f e h i m p
  have := h.isMean; have c := u.keepsConst e
  exact eventually_atTop.2 ⟨n₀ i m p, fun n l => ⟨_, _, deg i m p n l, le i m p n l,
    k i m p n l f e h (Skew.keepsShares c h fun r => Skew.generic_limit c r h fun x m o => t x m o f)⟩⟩

end RankTwoForms.Points
