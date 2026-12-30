import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.TestWithRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SubBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.BandIntersections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Factor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology FormsAsCovers.Graph
open Grand.Limit (Divisors)

variable {G : Given} (C : Choices G) (s : ℝ)

theorem slopeBand_eq_band_sub_div {p} (f : IsFinite (C.pr p).det) :
    C.bandData.B s p = (band (C.pr p).det (C.classes.ψ <| · + s) - ((C.pr p).chain.zp C.N + (C.pr p).chain.zp C.tube_family.d)) / 8 := by
  have _ : NeZero C.tube_family.d := ⟨C.tube_family.ne⟩
  have := (C.classes.outer.strict.hasSum (q := Summit.Exact.place C.k (-s) p) (show IsFinite (Summit.Exact.scale (-s) (C.pr p)).det from
    ⟨by simpa [(Infinity.Pole.legs_det _).1] using f.1, by rw [FormsAsCovers.Summit.Near.scale_mirror, f.2, mul_zero]⟩)).tsum_eq
  change ∑' σ, graph (Summit.Exact.scale (-s) (C.pr p)).det σ * _ = 4 * (2 * _) + ((Summit.Exact.scale (-s) (C.pr p)).det.zp _ + (Summit.Exact.scale (-s) (C.pr p)).det.zp _) at this
  rw [← (Equiv.addRight s).tsum_eq] at this
  have same (x) : graph (Summit.Exact.scale (-s) (C.pr p)).det (x + s) = graph (C.pr p).det x := (Summit.Exact.scale_graph _).trans (congrArg _ (add_neg_cancel_right ..))
  simp only [Equiv.coe_addRight, same, Infinity.True.Base.zp_det_eq_zp_chain, Summit.Exact.scale_chain_coordinate] at this
  rw [band, this, Choices.bandData, C.classes.class_params_eq.2.2.2]; dsimp; ring

theorem isConcaveBand_slopeBand_posPart [C.HasGrids] : Generic.IsConcaveBandAtFinitePlaces (C.bandData.B s)⁺ C.N C.pr (-s) := by
  have level (N) : Grand.Limit.IsConvex fun p => (C.pr p).chain.zp N := Divisors.sup_mem (Divisors.unit_mem (C.family.chains.unit _)) Grand.Limit.IsConvex.zero
  have div {D} (c : Grand.Limit.IsConvex D) := Tests.Space.mem_div (Y := FormsAsCovers.Near.Copy.whole C.T.P) c
  have concave : Grand.Limit.IsConvex (-C.bandData.B s) := by apply And.left; apply FormsAsCovers.Summit.Prime.Strong.convex_base
  have bell := C.classes.bell
  have d : (C.bandData.B s)⁺ ∈ (FormsAsCovers.Near.Copy.whole C.T.P).Div := Tests.Space.sup_div (neg_mem_iff.1 (div concave)) (zero_mem _)
  have nn (p N) : 0 ≤ (C.pr p).chain.zp N := le_max_right ..
  refine ⟨d, le_sup_right, ⟨_, ⟨_, concave, rfl⟩, fun p q => congrArg Neg.neg (max_eq_left ((lt_max_iff.1 q).resolve_right (lt_irrefl 0)).le)⟩, 8⁻¹, FormsAsCovers.Summit.Fibres.on_div d,
    fun _ => le_max_right .., by simp, fun i p q m l => ?_⟩
  have t := i.lt_graph (Fibres.places C.family G.two_le) q
  have le (x) (near : |x - -s| ≤ 1 / 4) (on : graph (C.pr p).det x ≠ 0) : C.bandData.B s p ≤ 8⁻¹ * (graph (C.pr p).det x - (C.pr p).chain.zp C.N) := by
    rw [C.slopeBand_eq_band_sub_div s (isFinite_of_graph (C.pr p).det_fixed on), band, tsum_eq_single x fun y => not_imp_comm.1 fun k => Tests.Global.graph_apart (C.pr p).det_fixed (left_ne_zero_of_mul k) on
      (by have a := (bell.near (right_ne_zero_of_mul k)).trans C.classes.small.2; have b := Real.log_two_gt_d9; clear * - a b near; grind)]
    linarith only [mul_le_of_le_one_right (graph_nonneg (C.pr p).det x) (bell.le (x + s)), nn p C.tube_family.d]
  exact le_of_le_of_eq (max_le (le _ l ((nn p _).trans_lt t).ne') (mul_pos (by simp) (sub_pos.2 t)).le) (congrArg (8⁻¹ * ·) (i.add_main q m).symm)

theorem exists_radius : ∃ v ∈ Set.Ioc (0 : ℝ) (1 / 64), ∀ t, |t| ≤ v → 0 < C.classes.ψ t :=
  let ⟨v, pos, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((C.classes.bell.smooth.continuous.tendsto 0).eventually_const_lt C.classes.bell.pos)
  ⟨v ⊓ 1 / 64, ⟨by positivity, inf_le_right⟩, fun _ l => h (by simpa using l.trans inf_le_left)⟩

def radius : ℝ := C.exists_radius.choose / 2

theorem radius_pos : 0 < C.radius := half_pos C.exists_radius.choose_spec.1.1

theorem family_top (i) : Infinity.True.IsFamily (C.pr <| C.place i ·) := (Summit.Near.Top.lifting C i).family C.family

theorem slopeBand_posPart_comp_place (i) : (C.bandData.B s)⁺ ∘ C.place i = (C.bandData.B s ∘ C.place 0)⁺ := funext fun _ => congrArg (max · 0) (C.bandData.base s (C.T.det_twin _ i 0))

variable [C.HasGrids]

theorem nonempty_pullbackFormula (i) (x : ℂ) :
    Nonempty (Generic.PullbackFormula (C.bandData.B s ∘ C.place 0)⁺ (C.pr <| C.place i ·) (Fibres.weightOf C.N (x • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s)) :=
  let ⟨f⟩ := (Summit.Near.Top.lifting C i).hom; have family := C.family_top i
  C.slopeBand_posPart_comp_place s i ▸ ((C.isConcaveBand_slopeBand_posPart s).pull (.of (C.family.nonempty_charts G.two_le).some) (fun _ => f.isPull.convex) ⟨family.chains.2, family.chains.3⟩).nonempty_pullbackFormula
    (family.nonempty_charts G.two_le).some ((C.bandData.suits.cutoff.cutoffAt (n := G.n) s).isShort (Fibres.tame_smul C.bandData.suits.tame x)).isRapid

@[reducible] def demand (l : List (Fin 2 × ℂ)) (few : l.length ≤ 2) : Fibres.Finer.FibreRefinement.LocalTestData C.toScene C.Top where
  place := C.place 0
  unit := (Summit.Near.Top.lifting C 0).unit
  convex _ := (Summit.Near.Top.lifting C 0).hom.some.isPull.convex
  pr := (C.pr <| C.place 0 ·)
  family := C.family_top 0
  det _ := rfl
  N := C.N
  φ := G.φ
  tame := C.bandData.suits.tame
  satake := G.bad.eventually_cofinite_notMem.mono G.form.satake
  ρ := Fibres.cutoffAt G.n C.bandData.ρ s
  ψ t := C.classes.ψ (t + s) / 8
  σ := s
  s := -s
  w := C.radius
  v := C.exists_radius.choose
  cut := C.bandData.suits.cutoff.cutoffAt s
  narrow := have h := C.exists_radius.choose_spec.1; ⟨C.radius_pos, half_lt_self h.1, h.2⟩
  Z := (C.bandData.B s ∘ C.place 0)⁺
  recipe := Classical.choice (by simpa only [one_smul] using C.nonempty_pullbackFormula s 0 1)
  bad := C.S
  profile := have bell := C.classes.bell
    ⟨by have := bell.smooth.continuous; fun_prop, .intro (isCompact_closedBall (-s) C.η) fun _ => not_imp_comm.1 fun n => by simpa [Real.dist_eq] using bell.near (left_ne_zero_of_mul n),
      fun _ => div_nonneg (bell.nonneg _) (by simp), fun t l => div_pos (C.exists_radius.choose_spec.2 _ (by rwa [neg_add_eq_sub, abs_sub_comm])) (by simp)⟩
  supportCondition 𝔭 good p f q := by
    have _ : NeZero C.tube_family.d := ⟨C.tube_family.ne⟩
    refine le_max_of_le_left (le_of_eq (.trans ?_ (C.slopeBand_eq_band_sub_div s f).symm))
    rw [← Infinity.True.Base.zp_det_eq_zp_chain, ← Infinity.True.Base.zp_det_eq_zp_chain, Summit.Near.det_zp_eq_zero_of_leg_pos C.family (C.classes.good 𝔭 good).1 q, Summit.Near.det_zp_eq_zero_of_leg_pos C.family (C.classes.good 𝔭 good).2 q]
    simp only [band, mul_div, tsum_div_const, add_zero, sub_zero]
  factors := l.map fun x => ((C.pr <| C.place x.1 ·), x.2)
  few := by rwa [List.length_map]
  families := List.forall_mem_map.2 fun x _ => ⟨C.family_top x.1, fun _ => C.T.det_twin _ x.1 0⟩
  o := C.o

end FormsAsCovers.Summit.Main.Choices
