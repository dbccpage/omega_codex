import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.RelationsAtTubePoints
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Main
import Gln.GaussianModel.RankTwo.Descent.Modules.FibreDimension
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.FlatFrames

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology MeasureTheory Lin.Sub RankTwoForms.Congruence.Limit

theorem Limit.exists_proper {U : Set Lattices.Lat} {η : ℝ} (u : MeasurableSet U) (e : 0 < η) :
    ∃ V, MeasurableSet V ∧ volume.real V ∈ Set.Ioo 0 1 ∧ volume.real (symmDiff V U) ≤ η := by
  have : Infinite Angle := ⟨fun _ => by simpa using Set.finite_univ.measure_zero (volume : Measure Angle)⟩
  have : Infinite Lattices.Lat := .of_injective (fun t : Angle => ((Lattices.slide t.lift : Lattices.G) : Lattices.Lat)) fun s t h => by
    rw [QuotientGroup.eq, Lattices.slide_inv, ← Lattices.slide_add, Lattices.width_one.mem] at h
    rw [← s.coe_lift, ← t.coe_lift, Angle.coe_eq_coe_iff]
    simpa [eq_neg_add_iff_add_eq] using h
  obtain ⟨O, n, o, d⟩ := exists_seq_infinite_isOpen_pairwise_disjoint Lattices.Lat
  have t := (summable_measure_toReal (μ := volume) (fun n => (o n).measurableSet) d).tendsto_atTop_zero
  obtain ⟨k, small⟩ := eventually_atTop.1 (t.eventually_le_const (half_pos e))
  have pos k : 0 < volume.real (O k) := ENNReal.toReal_pos ((o k).measure_ne_zero _ (n k).nonempty) (by simp)
  have m := (u.diff (o k).measurableSet).union (o (k + 1)).measurableSet
  refine ⟨_, m, ⟨(pos _).trans_le (measureReal_mono Set.subset_union_right), ?_⟩, ?_⟩
  · refine (measureReal_mono (s₂ := (O k)ᶜ) (Set.union_subset (fun _ h => h.2) (d k.succ_ne_self).subset_compl_right)).trans_lt ?_
    rw [probReal_compl_eq_one_sub (o k).measurableSet]
    linarith [pos k]
  exact (measureReal_mono (s₂ := O k ∪ O (k + 1)) (by grind)).trans ((measureReal_union_le ..).trans
    ((add_le_add (small k le_rfl) (small _ k.le_succ)).trans (add_halves η).le))

theorem Limit.boxed_mono {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {M : K.Mod Unit} {A W r κ D α Λ e e'}
    (h : Spread.Boxed w M A W r κ D α Λ e) (le : e ≤ e') : Spread.Boxed w M A W r κ D α Λ e' := by
  obtain ⟨_, _, _, _⟩ := h.pos
  exact { h with
    rk_le := by grw [← le]; exact h.rk_le
    flat := by grw [← le]; exact h.flat
    hull_le := by grw [← le]; exact h.hull_le
    cuts := fun N a b I _ S n o i s => (h.cuts N a b I S n o i s).map fun c => { c with gains := fun a b => (c.gains a b).trans (by linarith) } }

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {ℋ : Huge L S}
  {φ m : Lattices.Lat → ℝ} {𝒦 : Kinds φ} {y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit} {Y : Coordinate W} {R : S.Realises Y} {P : Arithmetic.Path W}
  {B : P.Chosen R (Canonical R)} {v Λ θ η x e : ℝ} {Q : Type} {E : BoundedBasesWithSubsystem ℋ 𝒦 y v} {𝒜 : Along ℋ 𝒦 y B} {𝒯 : Tubes P.toFar Y.toRules Q} {V 𝒱}
  (lim : 𝒯.IsLimit B V 𝒱) {T U : Set Site} {s : Multiset Member}

include lim in
theorem Tubes.IsLimit.exists_copy {A a} (h : IsCopy S 𝒱.value s U A a) : ∃ b, IsCopy S (𝒯.mirrored · P.ξ) s U A b ∧
    ∀ θ > 0, Tendsto (fun i => 𝒯.w i fun z => exc (redMod θ (a i z)) (redMod θ (b i z))) P.𝒰 (𝓝 0) := by
  induction h with
  | zero => exact ⟨_, .zero, by simp⟩
  | member g m =>
    refine ⟨_, .member g m, fun θ p => squeeze_zero (fun _ => Weight.nonneg _ fun _ => exc_nonneg ..) (fun i => ?_) (lim.near m p)⟩
    simp only [distMod_eq_dist _ _ p, (redMod θ).map_perm, Emb.excess_hom_eq]; gcongr; exact excess_le_dist₂ ..
  | add h h' d a b =>
    obtain ⟨⟨_, k, t⟩, _, k', t'⟩ := And.intro a b
    refine ⟨_, k.add k' d, fun θ p => squeeze_zero (fun _ => Weight.nonneg _ fun _ => exc_nonneg ..) (fun i => ?_) (add_zero (0 : ℝ) ▸ (t θ p).add (t' θ p))⟩
    rw [← Weight.map_add]; gcongr with z
    rw [(redMod_indep p (h.on_value 𝒱.on_value i z) (On.compl (h'.on_value 𝒱.on_value i z) d)).2]
    exact (excess_mono₃ le_rfl ((redMod θ).sup_le ..)).trans (excess_sup_sup ..)

namespace BoundedBasesWithSubsystem.Carried
variable (𝒞 : E.Carried 𝒜 𝒯)

theorem exists_sources : ∃ T, Nonempty (𝒞.Sources T) := by
  obtain ⟨⟨T₁, c₁, lies⟩, ⟨T₂, c₂, oZ⟩, T₃, c₃, ob⟩ := And.intro 𝒞.lies (And.intro (HasLim.exists_on 𝒞.sub) (HasLim.exists_on fun k => (E.basis k).graph))
  have c := (𝒞.countable.union (c₃.union (Set.countable_iUnion fun k => (𝒞.valid k).countable))).union (c₁.union c₂)
  obtain ⟨U, u, le, room⟩ := Limit.exists_room c
  have this i : ∃ s : Source (𝒞.point i) (𝒜.n i), s.Lies U ∧ ((∃ s : Source (𝒞.point i) (𝒜.n i), s.Lies U ∧ s.Onto (𝒞.sub (𝒜.k i)) (𝒞.lattice i)) →
      s.Onto (𝒞.sub (𝒜.k i)) (𝒞.lattice i)) := by have := Source.exists_lies (y := 𝒞.point i) (n := 𝒜.n i) (T := U); grind
  choose s l onto using this
  refine ⟨U, ⟨s, u, fun _ h => le (.inl (.inl h)), l, fun k z => On.mono (On.inl (On.inr (Class.relPreimage _ (On.inl (ob k))
    (On.inr (E.emb.on (On.mono ((𝒞.valid k).kernel_on z) (Set.subset_iUnion (fun k => (y k).1.sites) k))))))) le, ?_⟩⟩
  filter_upwards [lies, 𝒞.comm, 𝒞.onto] with i m comm ⟨_, _, e, r, r'⟩
  exact ⟨onto i (Source.exists_onto room (On.inr (On.inr (oZ _))) (Lies.inr (Lies.inl m)) comm e r r'), Lies.mono (Lies.inr (Lies.inl m)) le⟩

namespace Sources
variable {𝒞} (𝒮 : 𝒞.Sources T)

def more (c : U.Countable) : 𝒞.Sources (T ∪ U) := ⟨𝒮.s, 𝒮.countable.union c, fun _ h => .inl (𝒮.subset h), fun i => (𝒮.lies i).mono Set.subset_union_left,
  fun k z => On.inl (𝒮.on_gauss k z), 𝒮.onto.mono fun _ => .imp_right Lies.inl⟩

include lim

theorem le_hullAt {u : P.I → Weight _} (le : ∀ i, u i ≤ 𝒯.w i) (p : 0 < θ) (l : 0 ≤ Λ) (e : 0 < η)
    (h : ∀ᶠ i in P.𝒰, HasHull (u i) Λ (𝒜.rank i / 2 ^ s.card) (𝒜.κ i) (𝒞.lattice i) (𝒞.kernel i) (plain (𝒯.mirrored i P.ξ) s) θ x) : ∀ᶠ i in P.𝒰,
    𝒜.unit * (S.prod s).rank * x - η ≤ (𝒮.target.targetSample i * plain (𝒱.value i) s).hullAt (u i) θ (𝒜.unit * (3 * Λ) / 𝒮.target.r i) := by
  obtain ⟨U, A, a, ca, d⟩ := exists_isCopy (S := S) (v := 𝒱.value) s 𝒮.countable
  obtain ⟨b, cb, t⟩ := lim.exists_copy ca
  have u0 := 𝒜.pos
  have tend := ((𝒜.tendsto_unit.mul_const (S.prod s).rank).mul_const x).sub ((t θ p).const_mul (𝒜.unit * (3 * Λ)))
  filter_upwards [h, 𝒮.onto, 𝒮.ae_rank, 𝒮.r_le, tend.eventually_const_le (by simpa : 𝒜.unit * (S.prod s).rank * x - η < _),
    𝒜.tendsto_unit.eventually_le_const (by linarith : _ < 3 / 2 * 𝒜.unit)] with i h ⟨o, lies⟩ ae two near unit
  have r0 := 𝒞.rank_pos i; have ρ0 := 𝒮.target.pos i
  have κ0 : 0 < 𝒜.κ i := mul_pos (pow_pos (one_pos.trans_le (𝒦.one_le _)) _) (𝒞.valid _).κ_pos
  have oa z := On.compl (ca.on_value 𝒱.on_value i z) d
  have ob z := On.compl (cb.on_value (𝒯.on_mirrored (R := R)) i z) d
  have : HasLim (a i) := .of_on ca.countable (ca.on_value 𝒱.on_value i)
  have : HasLim (b i) := .of_on ca.countable (cb.on_value (𝒯.on_mirrored (R := R)) i)
  set t := 𝒜.unit * (3 * Λ) / 𝒮.target.r i
  have t0 : 0 ≤ t := by positivity
  have price : Λ * 𝒜.κ i ≤ t := by grw [le_div_iff₀ ρ0, two]; linear_combination 2 * Λ * unit
  have h₁ := (le_div_iff₀ (by positivity)).1 (h (b i) T lies (𝒮.on_kernel i) ob (cb.sample_top_eq_plain (𝒯.on_mirrored (R := R)) i))
  grw [(u i).hullAt_mono le_rfl price _ _ p (o.comm.1.trans (lat_within_ball _ 0))] at h₁
  have h₂ := hullAt_act_le (u i) (𝒮.s i).G (M := ball 0) (A := fun z => 𝒮.target.ker i z ⊔ b i z) (B := fun z => (𝒞.kernel i z ⊔ b i z).pow _) (by within)
    ((ae.filter_mono (Weight.ae_le (le i))).mono fun z r => by
      rw [Lin.Sub.pow_sup, preimage_sup_pow (𝒮.lies i).G (Class.pow _ (𝒮.on_kernel i z)) (ob z), pow_unit]; exact sup_le_sup_right (ite_eq_left r).le _) p t0
  have prod {a : _ → (𝒯.K i).Sub Unit} [HasLim a] (o : ∀ z, On Tᶜ (a z)) :=
    hullAt_product p (u i) (𝒮.target.on i) (𝒮.target.on_ker i) (Class.top _) o (𝒮.target.le i) (fun _ => rankModulo_red_of_le le_top) t0
  rw [o.act, ← lat_top, ← Samp.hullAt_sampled, ← inf_top_eq ⊤, ← sampledSystem_mul (Class.top _) (𝒮.target.on_ker i) (Class.top _) ob] at h₂
  replace h₂ := ((mul_le_mul_of_nonneg_left h₁ (𝒜.n i).cast_nonneg).trans ((mul_hullAt_le _ p t0 _).trans h₂)).trans_eq (prod ob)
  rw [← ca.sample_top_eq_plain 𝒱.on_value, prod oa]
  refine near.trans ((u i).le_hull fun J => ?_)
  have h₃ : (u i).share (fun z => redMod θ (𝒮.target.ker i z) ⊔ redMod θ (b i z)) J ≤ (u i).share (fun z => redMod θ (𝒮.target.ker i z) ⊔ redMod θ (a i z)) J +
      𝒮.target.r i * 𝒯.w i fun z => exc (redMod θ (a i z)) (redMod θ (b i z)) := by
    grw [← le i _ (Bdd.exc ..) fun _ => exc_nonneg .., ← Weight.const_mul, Weight.share, Weight.share, ← Weight.map_add]
    gcongr with z
    simpa using 𝒮.target.reduce.excess_ker_pow_sup_le (i := (θ, i)) (Z := J) (by simp [target]) ((redMod θ).on (oa z)) ((redMod θ).on (ob z)) z
  grw [(u i).hull_le _ _ _ J, h₃, mul_add, ← mul_assoc t, div_mul_cancel₀ _ ρ0.ne'] at h₂
  rw [S.rank_prod, one_div_pow]
  linear_combination h₂

theorem above (h : 𝒯.HasDim P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank s Λ m e) (l : 0 ≤ Λ) (mm : Measurable m) (b : Bdd m) {U} (u : MeasurableSet U) (p : 0 < η) :
    ∃ U', MeasurableSet U' ∧ volume.real (symmDiff U' U) ≤ η ∧ ∀ θ > 0, ∀ᶠ i in P.𝒰, 𝒜.unit * (S.prod s).rank * ((∫ x in U, m x) - e) - η ≤
      (𝒮.target.targetSample i * plain (𝒱.value i) s).hullAt (𝒯.part i U') θ (𝒜.unit * (3 * Λ) / 𝒮.target.r i) := by
  obtain ⟨C, C0, bd⟩ := b.exists_pos
  have c0 : 0 < 𝒜.unit * (S.prod s).rank := mul_pos 𝒜.pos (by simp [S.rank_prod])
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt (half_pos p) (𝒜.unit * (S.prod s).rank * C)
  obtain ⟨U', u', proper, near⟩ := exists_proper u (lt_min p ζ0)
  refine ⟨U', u', near.trans (min_le_left ..), fun θ q => (𝒮.le_hullAt lim (fun _ => Weight.restrict_le _ _) q l (half_pos p) (h U' u' proper θ q)).mono fun i => le_trans ?_⟩
  have int : Integrable m := .of_bound mm.aestronglyMeasurable C (.of_forall bd)
  have := restrict_le_add (.ofMeasure volume) U' U (φ := (m · / C)) fun z => by rw [abs_div, abs_of_pos C0, div_le_one C0]; exact bd z
  grw [Weight.restrict_ofMeasure_apply u (int.div_const C).restrict, Weight.restrict_ofMeasure_apply u' (int.div_const C).restrict,
    Weight.prob_ofMeasure (u.symmDiff u'), symmDiff_comm, near, min_le_right, integral_div, integral_div, div_add' _ _ _ C0.ne', div_le_div_iff_of_pos_right C0] at this
  nlinarith

def presented (k : Lin) [Tensor k] : Presented k S where
  sites := T
  countable := 𝒮.countable
  base _ := ⊥
  kernel _ := ⊥
  off _ := ⟨Class.bot _, Class.bot _⟩
  err _ := 0
  source := ⊤
  on_source := Class.top _
  unit := 𝒜.unit
  pos := 𝒜.pos
  rel _ := ⊥

omit lim in
theorem source_eq (𝒱 : Valued S ((𝒯.emb V).comp B.f) P.𝒰 𝒯.K 𝒯.w) : (𝒮.presented V.K).source = 𝒱.lim 𝒮.target.N := by simp [presented, target, Valued.lim]

omit lim in
theorem presents (𝒱 : Valued S ((𝒯.emb V).comp B.f) P.𝒰 𝒯.K 𝒯.w) : 𝒱.stages.Presents 𝒮.target.reduce (𝒮.presented V.K) :=
  Valued.presents (𝒮.source_eq 𝒱) rfl fun _ => ⟨le_top, by
    simpa [presented] using Stages.Takes.const (τ := 𝒮.target.reduce) (C := (⊥ : S.const.lin.Sub Unit)) (Class.bot _) (𝒱.rep 𝒮.target.N) fun _ => le_rfl⟩

theorem hasDim {Λ' e'} (h : 𝒯.HasDim P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank s Λ m e) (le : e ≤ e') (l : 0 ≤ Λ := by positivity) (eq : 3 * Λ = Λ' := by ring)
    (mm : Measurable m := by fun_prop) (b : Bdd m := by fun_prop) : (𝒮.presents 𝒱).meaning.fibre.HasDim (B.Q.map (𝒯.scales V)) s Λ' m e' := by
  subst eq
  refine ((Valued.isDeep V 𝒱 lim.filter lim.point).means _ (𝒮.source_eq 𝒱)).hasDim (by positivity) (𝒯.steady B V) fun U u η p => ?_
  obtain ⟨U', u', near, k⟩ := 𝒮.above lim h l mm b u p
  refine ⟨U', _, u', near, fun _ => Weight.restrict_le _ _, lim.law u', eventually_nhdsWithin_of_forall fun θ q => (k θ q).mono fun _ => le_trans ?_⟩
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg 𝒜.pos.le (by simp [S.rank_prod]))) _

theorem nonempty_sequence {α β} (e0 : 0 < e) (h : 𝒯.HasDegrees P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank α β e) (k : 𝒯.HasSpread P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank e) :
    Nonempty (Spread.Sequence 𝒱 𝒮.target 𝒜.unit (2 * e)) := by
  obtain ⟨Λ₀, l, h⟩ := h
  have u0 := 𝒜.pos
  refine ⟨lim.filter ▸ Spread.tendsto_depth, rfl, 𝒞.lattice, 𝒞.kernel, 𝒜.rank, 𝒜.κ, ?_, (𝒯.mirrored · P.ξ), 𝒯.on_mirrored (R := R), lim.values, 6 * Λ₀ + 1,
    by positivity, fun Λ η p => frequently_atTop.2 fun z₀ => ?_⟩
  · filter_upwards [𝒮.onto, 𝒮.r_le, 𝒜.tendsto_unit (Icc_mem_nhds (a := (1 - 2 * e) * 𝒜.unit) (b := (1 + 2 * e) * 𝒜.unit) (by nlinarith) (by nlinarith))] with i o r m
    exact ⟨o.2, 𝒮.on_kernel i, _, _, (𝒮.lies i).G, o.1.act, 𝒮.ker_le i, by linarith [𝒮.lt_r i, 𝒮.target.pos i], by rwa [mul_assoc]⟩
  obtain ⟨a, h, k, a0, big⟩ := (h.and ((k Λ).and ((eventually_gt_atTop 0).and (eventually_gt_atTop z₀)))).exists
  have t : Tendsto (fun q : ℝ × ℝ => ⌊a / q.1⌋₊ * q.1) Descent.late (𝓝 a) := by
    exact (((tendsto_nat_floor_mul_div_atTop a0.le).comp tendsto_inv_nhdsGT_zero).comp tendsto_fst_nhdsGT_zero).congr fun _ => by simp [div_eq_mul_inv]
  obtain ⟨ζ, box, ζ0⟩ := ((S.eventually_isBox p (half_pos a0) a).and self_mem_nhdsWithin).exists
  obtain ⟨q, ⟨-, -, -, h⟩, ⟨D, mem, Λ', ge, k⟩, ⟨q0, -⟩, are, lo, large, area, price⟩ := (h.and <| k.and <| eventually_pos_and_pos.and <| (Pads.eventually_skew_mirror_admissible ζ0).and <|
    (t.eventually_const_le (half_lt_self a0)).and <| (t.eventually_const_le big).and <|
    (((t.pow 2).const_mul (1 + 2 * e)).eventually_const_le (by gcongr; linarith : (1 + e) * a ^ 2 < _)).and <|
    ((t.pow 2).const_mul 2).eventually_const_le (by nlinarith : a ^ 2 < _)).exists
  have hi := (floor_mul_mem q0 a0.le).2
  replace box := box _ _ are fun _ => ⌊a / q.1⌋₊
  have sc (i) : (![skew q.1 q.2, (skew q.1 q.2).mirror] i).scale i = q.1 := by fin_cases i <;> simp [q0]
  simp only [sc] at box
  have sq := pow_le_pow_left₀ (by positivity) hi 2
  refine ⟨_, large, blocksOf q a a, D, ⟨sq.trans mem.1, mem.2.trans area⟩, ⟨_, box fun _ => ⟨lo, hi⟩, by simp [blocksOf, blocks]⟩, fun ε ε0 => ?_, Λ', ge,
    by rw [S.rank_prod, one_div_pow]; exact k.mono fun _ h => boxed_mono h (by linarith)⟩
  obtain ⟨U, -, -, h⟩ := 𝒮.above lim h (by positivity) measurable_const (.const _) .univ ε0
  rw [lim.filter, eventually_depths]
  filter_upwards [eventually_gt_atTop 0] with θ θ0
  filter_upwards [h θ θ0] with i h
  have := 𝒮.target.pos i
  rw [← sub_le_iff_le_add, mul_one]
  refine le_trans ?_ (h.trans ((Samp.hullAt_mono _ _ le_rfl (Λ' := 𝒜.unit * ((6 * Λ₀ + 1) * (⌊a / q.1⌋₊ * q.1) ^ 2) / 𝒮.target.r i) (by gcongr _ * ?_ / _; nlinarith)).trans ?_))
  · rw [mul_right_comm, Measure.restrict_univ, integral_const, probReal_univ, one_smul, S.rank_prod]
    gcongr _ * ?_ - _; nlinarith
  rw [Samp.hullAt_eq_hull .., Samp.hullAt_eq_hull ..]
  exact Weight.le_hull _ fun J => (Weight.hull_le _ _ _ _ J).trans (by gcongr; exact Weight.restrict_le _ _ _ (Bdd.exc ..) fun _ => exc_nonneg ..)

end Sources

theorem hasType {C : ℝ} (C0 : 0 < C) : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ {φ v Q y} {𝒦 : Kinds φ} {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {E : BoundedBasesWithSubsystem ℋ 𝒦 y v}
    {𝒜 : Along ℋ 𝒦 y B} {𝒯 : Tubes P.toFar Y.toRules Q} (𝒞 : E.Carried 𝒜 𝒯) {ψ}, Measurable ψ → Bdd ψ →
    𝒯.HasDegrees P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank (fun Λ => 1 - ψ Λ) (fun Λ => 1 + ψ Λ) (C * c ^ 2) → 𝒯.HasSpread P.ξ 𝒞.lattice 𝒞.kernel 𝒜.κ 𝒜.rank (C * c ^ 2) →
      ∃ g : ∀ i, E.K.Res.Map Unit (Fin (𝒜.n i)), (∃ T : Set Site, T.Countable ∧ ∀ i, On T (g i).graph) ∧
        (∀ᶠ i in P.𝒰, (g i).range ≤ (red (E.Z (𝒜.k i))).pow _) ∧ ∀ T : Set Site, T.Countable → Nonempty (E.HasType 𝒜 g T ψ (c ^ (3 / 5 : ℝ))) := by
  have t : Tendsto (fun c : ℝ => C * c ^ (4 / 5 : ℝ)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop (disch := norm_num)) _ _ (by simp)
  filter_upwards [Spread.hasSpread (mul_pos two_pos C0), self_mem_nhdsWithin, nhdsWithin_le_nhds (t.eventually_le_const one_pos)]
    with c spread (c0 : 0 < c) (small : _ ≤ _) φ v Q y 𝒦 P B E 𝒜 𝒯 𝒞 ψ m b h k
  replace small : C * c ^ 2 ≤ (c ^ (3 / 5 : ℝ)) ^ 2 := (mul_le_of_le_one_left (sq_nonneg _) small).trans_eq' <| by
    rw [sq (c ^ _), mul_assoc, ← Real.rpow_add c0, ← Real.rpow_add c0]; norm_num
  obtain ⟨T₀, ⟨𝒮₀⟩⟩ := 𝒞.exists_sources
  refine ⟨𝒮₀.g, ⟨_, 𝒮₀.countable, 𝒮₀.on_g⟩, 𝒮₀.onto.mono fun _ h =>
    le_of_eq (by simpa [𝒞.incl_sub] using congrArg (𝒞.field.incl ·) h.1.range), fun T t => ?_⟩
  let 𝒮 := 𝒮₀.more t
  obtain ⟨V, -⟩ := exists_valuedProd P.𝒰 𝒯.K (θ := fun _ => 1) (by simp)
  obtain ⟨𝒱, lim⟩ := 𝒯.exists_isLimit B V
  have old i {ι : Type} [Finite ι] (X : L.Sub ι) : 𝒞.place i (red (E.emb (ℋ.old X))) = 𝒯.world i X := 𝒞.incl_old X ▸ 𝒞.point_old i X
  refine ⟨⟨𝒯.K, 𝒞.field, fun X => 𝒞.incl_old X ▸ 𝒞.field.incl_mem _, 𝒞.rich, 𝒞.place, by simpa only [old] using 𝒯.test, V, 𝒯.emb V, 𝒯.scales V,
    fun X _ => by simpa only [old] using 𝒯.emb_lim V X⟩,
    fun i => (𝒮.s i).β, fun i => (𝒮.s i).bijective, 𝒮.presented V.K, Set.subset_union_right, fun i => (𝒮.lies i).β, rfl, rfl, (𝒮.presents 𝒱).meaning.fibre,
    fun s J _ A δ d j o t => ⟨by simp [Sources.presented], by
      simpa only [Valued.lim, lim.point, ValuedLimit.lim, Maass.PPoint.through_apply] using 𝒮.takes lim s d J j o t⟩,
    spread (𝒮.presents 𝒱) rfl (by rw [mul_assoc]; exact (𝒮.nonempty_sequence lim (by positivity) h k).some), ?_⟩
  obtain ⟨Λ, l, h⟩ := h
  exact ⟨3 * Λ, (h.and (eventually_gt_atTop 0)).mono fun a ⟨h, a0⟩ => h.mono fun p ⟨h₁, h₂, h₃, h₄⟩ =>
    ⟨𝒮.hasDim lim h₁ small (b := by rw [Pi.mul_def]; fun_prop), 𝒮.hasDim lim h₂ (by gcongr), 𝒮.hasDim lim h₃ (by gcongr), 𝒮.hasDim lim h₄ (by gcongr)⟩⟩

end BoundedBasesWithSubsystem.Carried
end RankTwoForms.Congruence
