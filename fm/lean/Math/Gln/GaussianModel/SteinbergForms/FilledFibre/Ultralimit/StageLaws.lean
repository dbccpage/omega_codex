import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameMultiple
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FilledFibre

noncomputable section
namespace SteinbergForms.Filling.Limit.Levels
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Setting Pt Roots)
open Divisor (deg Ample)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O} {D E : Divisor (m + 1)}
  (Z : Levels C 𝒰 out) (v w : Norm m)

abbrev scene : Scene K 𝒰 (L.toG.prod L.toSL).range where
  toGerms := Z.germs ((1, 0), ·)
  disc := Z.disc
  slope := Z.slope
  based := Z.based
  incl {D E _} l a b := ⟨_, Z.limited_co (1, 0) (fun i => ((Z.level i).sec (1, 0) D D).on_fn) (Z.deep_read _ _ D D E (sub_one_lt _)),
    Vanish.acts (by simpa using Z.vanish_sec (1, 0) (1, 0) l a b D)⟩

def read (D E : Divisor (m + 1)) (i : I) : Bop K := (Z.level i).read v E ((Z.level i).frame D)
abbrev scale (D : Divisor (m + 1)) (i : I) : Bop K := (power K (-(Z.level i).height v D))⁻¹.1
def lift (D : Divisor (m + 1)) (i : I) : Bop K := (Z.level i).co (1, 0) D ((Z.level i).sec v D D).fn * Z.scale v D i

theorem deep_scale {t} (l : t < Z.cross v v D) : ∀ᶠ i in 𝒰, Deep t (Z.scale v D i) :=
  ((Z.tendsto_height v D).eventually_const_le l).mono fun _ _ => (Deep.power_inv _).mono

theorem null_scale {a : I → Bop K} (h : ∀ t, Tendsto (fun i => Z.copies i * (a i).len t) 𝒰 (𝓝 0)) (D t) :
    Tendsto (fun i => Z.copies i * (a i * Z.scale v D i).len t) 𝒰 (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) ((Z.deep_scale v (sub_one_lt (Z.cross v v D))).mono fun _ d =>
    mul_le_mul_of_nonneg_left (d.len_mul_right _ (sub_add_cancel ..).ge) (by simp)) (h _)

theorem null_sec (u D F E t) : Tendsto (fun i => Z.copies i * (((Z.level i).read w E ((Z.level i).sec v D F).fn -
    (Z.level i).read w E ((Z.level i).sec u D D).fn * (Z.level i).co u D ((Z.level i).sec v D F).fn) * Z.scale v D i).len t) 𝒰 (𝓝 0) := by
  have d := (Z.deep_read v w D F E (sub_one_lt _)).mp <| (Z.deep_read u w D D E (sub_one_lt _)).mp <|
    (Z.deep_co u (sub_one_lt _) (Z.deep_read v u D F D (sub_one_lt _))).mono fun _ c b a =>
      (Deep.mono a (min_le_left ..)).sub (Deep.mul b c (min_le_right ..))
  exact Z.null_scale v (fun t => by simpa using (Z.vanish_sec v u le_rfl le_rfl le_rfl F).null w (by simpa using d) t) D t

theorem null_lift (D E t) : Tendsto (fun i => Z.copies i *
    ((Z.level i).read w E ((Z.level i).sec v D D).fn * Z.scale v D i - Z.read w D E i * Z.lift v D i).len t) 𝒰 (𝓝 0) := by
  simpa only [sub_mul, mul_assoc, read, lift] using Z.null_sec v w (1, 0) D D E t

theorem read_lift (D t) : Tendsto (fun i => Z.copies i * ((Z.level i).all v D - Z.read v D D i * Z.lift v D i).len t) 𝒰 (𝓝 0) := by
  let a (i) := (Z.level i).all v D - (Z.level i).read v D ((Z.level i).sec v D D).fn * Z.scale v D i
  have d : ∀ᶠ i in 𝒰, Deep (-2) (a i) := by
    filter_upwards [Z.deep_read v v D D D (sub_one_lt _), Z.deep_scale v (sub_one_lt (Z.cross v v D))] with i a b
    exact ((Z.level i).jets v D).blocks.proj_sum.deep.mono.sub (a.mul b)
  have r := Z.null_of_rank (t := t) d (squeeze_zero (fun i => mul_nonneg (by simp) (a i).rank_nonneg) (fun i => ?_) (Z.rank_gap v D))
    (.of_forall fun _ => Bop.small_of_rank le_rfl)
  · refine squeeze_zero (fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) (fun i => ?_) (add_zero (0 : ℝ) ▸ r.add (Z.null_lift v v D D t))
    grw [← mul_add, ← Bop.len_add_le, sub_add_sub_cancel]
  set S := (Z.level i).sec v D D
  have : a i = ((Z.level i).all v D - S.top) * a i - (S.top * (Z.level i).read v D S.fn - S.top * (power K (-(Z.level i).height v D)).1) * Z.scale v D i := by
    simp only [a, sub_mul, mul_sub, ← mul_assoc, Level.all_read, ((Z.level i).jets v D).blocks.proj_sum.idem, S.top_all, Units.mul_inv_cancel_right]; abel
  grw [this, Bop.rank_sub_le, Bop.rank_mul_le_left, Bop.rank_mul_le_left _ (Z.scale ..), mul_add, S.near]

theorem len_read (a : Ample D) (b : Ample E) {ε} (p : 0 < ε) :
    ∀ᶠ i in 𝒰, (min (deg D 0) (deg E 0) * min (deg D 1) (deg E 1)) ^ m - ε ≤ Z.copies i * (Z.read v D E i * Z.lift v D i).len 1 := by
  obtain ⟨δ, ⟨d, l⟩, e⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_const_lt
    (f := fun δ : ℝ => (1 - δ) * (min (deg D 0) (deg E 0) * min (deg D 1) (deg E 1)) ^ m) (sub_lt_self ((min (deg D 0) (deg E 0) * min (deg D 1) (deg E 1)) ^ m) p)))).exists
  have T := ((((Z.tendsto_top v a b).sub Z.slack_arbitrarily_small).const_mul (1 - δ)).sub (Z.null_sec v v v D E E (1 - δ))).sub (Z.null_lift v v D E 1)
  simp only [sub_zero] at T
  filter_upwards [T.eventually_const_le e, Z.deep_co v (s := -δ) (by linarith) (Z.deep_read v v D E D (sub_lt_self _ (half_pos d)))] with i e c
  set S := (Z.level i).sec v D E
  set x := (Z.level i).read v E S.fn
  set y := (Z.level i).read v E ((Z.level i).sec v D D).fn
  have k : (0 : ℝ) ≤ Z.copies i := by simp
  have h₁ := Bop.count_le_add 0 S.top (S.top * (x * Z.scale v D i))
  grw [S.proj.count le_rfl, S.proj.deep.count_mul_left (t := 0) _, ← Bop.count_neg _ (_ - _), Bop.count_le_rank _ (-_),
    show -(S.top - S.top * (x * Z.scale v D i)) = (S.top * x - S.top * (power K (-(Z.level i).height v D)).1) * Z.scale v D i by simp [sub_mul, mul_assoc],
    Bop.rank_mul_le_left] at h₁
  have h₂ := (Bop.mul_count_le (x * Z.scale v D i) (sub_pos.2 l).le).trans (Bop.len_le_add _ _ (y * (Z.level i).co v D S.fn * Z.scale v D i))
  rw [← sub_mul, mul_assoc y, ← (Commute.units_inv_left (power_comm _ (Level.co ..))).eq, ← mul_assoc y, sub_zero] at h₂
  grw [c.len_mul_right (t := 1) _, Bop.len_le_add 1 _ (Z.read v D E i * Z.lift v D i)] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ k, mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ k) S.near) (sub_pos.2 l).le]

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

abbrev stages : Stages (m + 1) K 𝒰 (G × Pt (m + 1)) (Norm m) where
  toRegularFormGerms := Z.scene.regulars
  core := C.room 3
  core_subset := C.room.mono (by simp)
  spare := C.infinite 3
  unit := 1
  unit_pos := one_pos
  proj D i := ((Z.level i).sec (1, 0) D D).top
  isProj _ _ := Level.Sec.proj _
  on_proj _ _ := Level.Sec.on_top _
  rank_proj D := by simpa using Z.rank_top (1, 0) D
  acts_proj D := Vanish.acts ⟨1, .one, fun _ _ _ => .of_forall fun _ => by simpa [Level.Sec.fn_top] using .zero⟩
  rel_bounded D := ⟨_, Z.ball_mem, fun x k => by
    have := Stokes.Grows.mk ⟨_, Z.tendsto_quality⟩
    obtain ⟨t, h⟩ : ∃ t : ℕ, ∀ᶠ i in 𝒰, ∀ z ∈ {z : Pt _ | dist (x i).2.entry z.entry < (Z.plan i).slack ∧ z.base ∈ Z.disc i}, ordAt z D ≤ t := by
      by_contra h
      obtain ⟨N, t, h⟩ := Stokes.exists_slow fun t => Ultrafilter.eventually_not.2 (not_exists.1 h t)
      exact Ultrafilter.eventually_not.1 h (Z.exists_ordAt (Z.tight_ball k) le_rfl (tendsto_natCast_atTop_atTop.comp t))
    refine ⟨-1 - t, ?_⟩
    filter_upwards [h, (Z.tight_ball k).subset Z.tendsto_quality] with i h s
    simp only [op_one, one_smul, op_zero, zero_smul, sub_zero]
    refine Z.low_ball ((Level.Sec.le _).mono (by simp) (s · · |>.1) fun z k => Leaf.negPower_le_negPower.2 ?_)
    linarith [h z k, (Z.plan i).margin_lt_one, (Z.plan i).rise_eq k.2, (Z.plan i).weight_gauss (Stokes.log_ne_of_mem (Z.disc_subset i k.2) le_rfl) D]⟩
  Idx v i := ((Z.level i).list v).J
  pt v i := ((Z.level i).list v).point
  mass v i := (Z.level i).mass v
  pt_mem := Z.point_mem
  height v := Z.cross v v
  height_eq v j := Z.cross_eq v v (Z.point_pieces v j)
  block v E i := ((Z.level i).jets v E).block
  blocks v E i := ⟨(Level.Jets.blocks _).1, fun j => ((Level.Jets.blocks _).on j).mono (C.room.mono (by simp))⟩
  rank_block v E ε p := by
    by_cases a : Ample E
    swap; · simp [Level.Jets.zero _ (a ·.1), volume_zero (C := C) a, p]
    filter_upwards [Z.ready v a, Metric.tendsto_nhds.1 (Z.rank_all v E) ε p] with i r h j
    have e : ((Z.level i).mass v).prob {j} = (Z.level i).share v j := by classical simp [Level.mass, Weight.prob, Pi.single_apply]
    rw [Level.Jets.rank _ j r, e, (Z.plan i).volume_thick _ a, ← Level.rank_all _ v r, mul_comm, one_mul, ← sub_mul, abs_mul, abs_of_nonneg (Level.share_nonneg ..)]
    exact mul_le_mul_of_nonneg_right h.le (Level.share_nonneg ..)
  read := Z.read
  limited_read v D E := ⟨⟨_, C.countable 3, fun _ => Level.on_read _ v (Level.Sec.on_fn _)⟩, _, Z.deep_read (1, 0) v D D E (sub_one_lt _)⟩
  on_read v _ _ _ := Level.on_read _ v (Level.Sec.on_fn _)
  sum_read v _ _ _ := Level.all_read _ v _
  read_rel := fun v D D' E _ _ t ⟨U, r, p, h⟩ => ⟨t, by
    filter_upwards [h, (Z.tight_pieces v ∅).subset Z.tendsto_quality, Z.small v p] with i h b s j u w _ _ k
    simp only [read, ← op_smul_eq_mul u, ← op_smul_eq_mul w, ← map_smul, ← map_sub, Level.block_read]
    exact Level.Jets.deep _ j ((k _ _ fun x m => h _ _ (s j x m)).mono inter_subset_left (fun z m => ⟨m, (b z (mem_iUnion.2 ⟨j, m⟩)).2⟩) fun _ _ => le_rfl)⟩
  lift := Z.lift
  limited_lift v D := (Z.limited_co (1, 0) (fun _ => Level.Sec.on_fn _) (Z.deep_read v _ D D D (sub_one_lt _))).mul
    ⟨⟨∅, by simp, fun _ => (Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)⟩, _, Z.deep_scale v (sub_one_lt _)⟩
  lift_sum v D i := by
    have e : op ((Z.level i).all v D) • ((Z.level i).sec v D D).fn = ((Z.level i).sec v D D).fn := by
      rw [← Level.Sec.fn_top, smul_smul, ← op_mul, Level.Sec.top_all]
    conv_rhs => rw [lift, ← e, Level.co, map_smul]
    simp only [lift, Level.co, op_smul_eq_mul, mul_assoc, (Commute.units_inv_left (power_comm _ ((Z.level i).all v D))).eq]
  read_lift := Z.read_lift
  null_read {v w D c t} E h l := by
    replace h := (Z.cross_eq v w (Z.point_pieces w fun _ => Classical.ofNonempty) D).ge.trans (h _)
    obtain ⟨s, a, b⟩ := exists_between (show t + Z.cross v w D < Z.cross v v D by linarith)
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) ?_ (Z.null_lift v w D E t)
    filter_upwards [Z.deep_read v w D D E (t := t - s) (by linarith), Z.deep_scale v b] with i a b
    grw [Bop.len_le_add t (Z.read .. * _), (a.mul b (θ := t)).len, zero_add, ← Bop.len_neg, neg_sub]
  len_read v D E h ε p := by
    by_cases a : Ample D ∧ Ample E
    · convert Z.len_read v a.1 a.2 p using 3
      obtain h | h := h
      exacts [by rw [min_eq_left (Divisor.volume_le h), volume_eq a.1]; simp [h _], by rw [min_eq_right (Divisor.volume_le h), volume_eq a.2]; simp [h _]]
    refine .of_forall fun i => le_trans ?_ (mul_nonneg (by simp) (Bop.len_nonneg ..))
    obtain a | a := not_and_or.1 a <;> simp [volume_zero (C := C) a, p.le]
  deep_gauss D ε p := by
    filter_upwards [Z.deep_read (1, 0) (1, 0) D D D (sub_lt_self _ p), Z.deep_scale (1, 0) (sub_lt_self (Z.cross _ _ D) (half_pos p)),
      Z.deep_co (1, 0) (s := -(ε / 2)) (by linarith) (Z.deep_read (1, 0) (1, 0) D D D (sub_lt_self _ (half_pos (half_pos p))))] with i a b c
    exact ⟨c.mul b, a⟩

abbrev tower {y : O → Roots Cl} (h : ∀ o, (Z.outline o).area.centre = Roots.up (y o)) : Tower K 𝒰 (L.toG.prod L.toSL).range out y where
  scene := Z.scene
  stages := Z.stages
  eq := rfl
  unit_eq := rfl
  mem_disc i := (Z.plan i).mem_set.2 (by simp [h])
  disc_subset {r} p := Z.fine (p := fun o N => (Z.outline o).disc N.depth ⊆ Metric.ball (Roots.up (y o)) (r o)) fun o => by
    obtain ⟨t, e⟩ : ∃ t, ⟨r o, (p o).le⟩ = Leaf.pw t := ⟨_, (pw_neg_logb_of_pos (c := ⟨r o, (p o).le⟩) (p o)).symm⟩
    refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - (Z.outline o).area.depth)).mono fun q l => .of_forall fun _ => .of_forall fun _ _ _ z k => ?_
    rw [mem_ball_iff_norm, ← h]
    exact (((Z.outline o).mem_set.1 k).trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by dsimp only; linarith))).trans_eq e.symm
  near := id
  height_smul b r l := (Z.cross_single (b, r) l).trans (by simpa using (Z.cross_single (1, r) l).symm)
  height_coord r k j := by
    have : Z.ratio r (.coord k j) = Leaf.pw (r k j) := le_antisymm (Finset.sup_le fun i _ => by by_cases e : i = j <;> simp [Wall.coord, e, (Z.side_pos k).ne'])
      (Finset.le_sup_of_le (Finset.mem_univ j) (by simp [Wall.coord]))
    simpa [this, coe_power₂, Real.logb_rpow pos one_lt.ne'] using Z.cross_single (1, r) (.coord k j)
  bounded v := (Z.bounded v).imp fun _ h => ⟨h.1, h.2.mono fun _ h j => h j _ (Setting.Listing.point_mem ..).2⟩
  incidence j u := tendsto_nhds_of_eventually_eq <| Z.generic (1, 0) (p := fun _ z => ‖z.incidence j‖ = 1) (fun P _ => Leaf.Vertex.generic_incidence _
    (funext fun _ => Units.ext (by simp [Outline.vertex])) (funext₂ fun _ _ => P.round_zero) j) (Z.point_pieces _ u)

end SteinbergForms.Filling.Limit.Levels
