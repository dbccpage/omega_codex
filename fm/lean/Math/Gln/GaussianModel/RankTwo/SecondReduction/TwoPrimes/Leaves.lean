import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Pencil
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.Chart
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.TorsionDegree
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Farey
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ExtensionOfValuations
import Gln.GaussianModel.RankTwo.Planes.FactorExchange
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Finset Orbits Leaf Frames MeasureTheory
open Lattices (G)

theorem Frames.Mostly.le_of_long {δ c} {f : G → ℝ} (h : Mostly δ f) (l : ∀ᶠ g in long, c ≤ f g) (p : 0 ≤ c) : c ≤ δ := by
  obtain ⟨e, s, k⟩ := h
  obtain ⟨T, l⟩ := eventually_atTop.1 (eventually_comap.1 l)
  have m : MeasurableSet {g : G | Lattices.markLen (Lattices.mark g) < T} := measurableSet_lt (by fun_prop) measurable_const
  refine ge_of_tendsto (by simpa using ((Dense.tendsto_mark one_pos T).mul_const c).const_add δ) ?_
  filter_upwards [s.le, eventually_gt_atTop 0] with R i r
  have := Lattices.isProbability_box (c := 0) r one_pos
  have j := (integrable_const (μ := Lattices.boxLaw 0 R 1) c).indicator m
  have := integral_mono (integrable_const c) ((s.integrable R).add j) fun g => by
    by_cases t : Lattices.markLen (Lattices.mark g) < T
    · simpa [t] using s.nonneg g
    · simpa [t] using (l _ (not_lt.1 t) g rfl).trans (k g)
  rw [integral_add' (s.integrable R) j, integral_indicator_const _ m] at this
  simp at this; linarith

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {F₀ : Far W} [F₀.Principal] {f₀ : SitedFieldEmbedding S.const.lin F₀.K} {ι : Type} [Finite ι] {N : Piece S} {b : ℝ}

theorem DegreeLe.ht_le {C A : Ω.Sub Unit} (h : DegreeLe S (sys C A) 0 b) (p : 0 < exc C A) : ht (S.line.emb (C ⊓ A)) ≤ exc C A * b :=
  (Change.ht_le_iff.2 fun n => by
    have := h n n.cast_nonneg
    rwa [Height.tilt_sys _ trivial trivial, div_le_iff₀' p, ← PHom.map_inf _ trivial trivial] at this).2

theorem degreeLe_member (m) : DegreeLe S (S.sys m) 0 (m.scale 0) := fun Λ l => by
  have := (tiltHt_le_ht l (S.bdl (S.formula_member m))).trans_eq (S.ht_act m (by simpa [Members.member] using S.formula_member 1))
  rw [Members.sys, Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial, top_inf_eq, show exc ⊤ (S.member m) = 1 / 2 by norm_num [exc], div_le_iff₀ one_half_pos]
  rwa [S.ht_coord] at this

variable {Θ : Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Reciprocity] [Q.HasMembers Y]

structure Link.Good (Λ : Link R F₀ f₀) : Prop where
  long : LongLeaves Y f₀ Λ.P₀
  unit : ∃ c, Λ.F.HasUnit Q c
  old : ∃ j : SitedFieldEmbedding L F₀.K.Res, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), j X = red (F₀.limit.lim fun _ => X)

namespace Link
variable {Q} {Λ : Link R F₀ f₀} (γ : Λ.Good Q) {T : Set Site} {φ : F₀.K.Map Unit Unit} {ψ : Λ.F.K.Map Unit Unit} {O : Sys Ω} {A : F₀.Pt → F₀.K.Sub Unit}
  {X : Marked Λ.leaves.leaf}

theorem sharp (h : Λ.Pair N T φ ψ) (d : Disjoint Λ.P.low.sites T) :
    Λ.P.Sharp (N.inBasis Y Λ.f ψ) N.sys.rank (ht (S.line.emb (S.const.incl N.C ⊓ N.eval S.const.incl S.member))) ∧
      Tendsto (Far.rank (N.inBasis Y Λ.f ψ)) long (𝓝 N.sys.rank) := by
  have k := d.mono_right h.fst.sites
  have := Sharp.Limit.sharp_piece Λ.P.toPolys Λ.embeds (Sharp.fareyBound _) N.member (R.sites_eq ▸ N.apart) (fun a => R.sites_eq ▸ k.mono_right (N.subset_sites a))
    (S.const.incl_mem N.C) (S.const.incl_mem N.C') (S.const.incl.on (On.compl N.on_C k)) (S.const.incl.on (On.compl N.on_C' k)) (On.compl h.snd.on d)
    (by obtain ⟨t, l⟩ := h.snd.ge; simpa using (ValuedField.span.mono h.snd.le).antisymm (by simpa using ValuedField.span.mono l))
  rw [SubField.toLin_incl, ← Sys.rank_sys] at this; exact this

theorem longDegree (h : Λ.Pair N T φ ψ) (d : Disjoint Λ.P.low.sites T) (p : 0 < N.sys.rank) (l : DegreeLe S N.sys 0 b) : LongDegree Λ.P (N.inBasis Y Λ.f ψ) b :=
  Frames.longDegree (sharp h d).1 (h.snd.system R d).choose_spec (sharp h d).2 (by unfold Piece.sys at *; rw [Sys.rank_sys] at p ⊢; exact l.ht_le p)

theorem hasDegree (h : Λ.Pair N T φ ψ) {A B} (e : N.inBasis Y Λ.f ψ = A) (x : Λ.leaves.Has A) (s : Λ.P.System A B) (c : T.Countable) (d o) (p : 0 < N.sys.rank)
    (l : DegreeLe S N.sys 0 b) : (x.marked s c d o).HasDegree b := by
  subst e; exact Frames.hasDegree x s c d o (longDegree h d p l) (sharp h d).2 p

include γ

theorem Has.rank (h : Λ.Has O A X) : F₀.gauss.share (red <| A ·) ⊤ = O.rank := by
  have k {ε} := (h.hasPencils γ.long).share (ε := ε) ⊤
  obtain ⟨N, φ, ψ, h, o, -, x⟩ := h
  simp only [show Λ.down (⊤ : Lin.Sub _ Unit) = ⊤ by simp, show Λ.field.fibres.incl (⊤ : Lin.Sub _ Unit) = ⊤ by simp, Marked.leafShare_top, x.r] at k
  refine (eq_of_abs_sub_nonpos (not_lt.1 fun p => ?_)).symm
  linarith [(k (half_pos (half_pos p))).le_of_long (((o.rank_eq ▸ (sharp h X.disjoint).2).sub_const _).abs.eventually_const_le (half_lt_self p)) (half_pos p).le]

def leafFibreEmbedding : PartialFieldEmb Λ.known Λ.field.fibres.lin := Series.compose Λ.field.fibres.toLin (γ.old.choose.toPartialFieldEmb _) fun _ _ X x =>
  show Λ.field.fibres (γ.old.choose X) from γ.old.choose_spec X ▸ Λ.field.fibres_red (Λ.emb_compatibility x).1

theorem fibres_incl_eq_red_lim {Z : L.Sub ι} (z : Λ.known Z) : Λ.field.fibres.incl (leafFibreEmbedding γ Z) = red (F₀.limit.lim fun _ => Z) := by
  change Λ.field.fibres.incl (Λ.field.fibres.toLin (γ.old.choose Z)) = _
  rw [γ.old.choose_spec, SubField.incl_toLin (Λ.field.fibres_red (Λ.emb_compatibility z).1)]

theorem leaves_incl_down_eq_red_lim {Z : L.Sub ι} (z : Λ.known Z) : Λ.leaves.field.incl (Λ.down (leafFibreEmbedding γ Z)) = red (Λ.F.limit.lim fun _ => Z) := by
  rw [incl_down, fibres_incl_eq_red_lim γ z, Λ.valued.res_red (Λ.emb_compatibility z).1, ← (Λ.emb_compatibility z).2]

theorem steady (m : Member) (n : ℕ) {ε} (e : 0 < ε) : ∀ᶠ s in atTop, Mostly ε fun g =>
    dist ((Λ.member (m * .of 1 s)).jet g n) ((Λ.down (leafFibreEmbedding γ (Y.member ⟨g, 1, 1, 0⟩ (m * .of 1 s).mirror))).pow _) := by
  obtain ⟨c, u⟩ := γ.unit
  filter_upwards [((tendsto_comap_iff (f := Leg.real) (g := Leg.toReal)).2 (Real.tendsto_exp_atTop.comp Real.tendsto_log_atTop)).eventually (Dense.eventually_integral_boxLaw_le u Λ.disjoint Λ.P.points_pt m n e)] with s l
  rw [show Member.ofLegs 1 (.real s) = .of 1 s by rw [← Leg.real_one]; rfl] at l
  generalize m * Member.of 1 s = m at *
  have a (g) : Λ.leaves.field.incl (Λ.down (leafFibreEmbedding γ (Y.member ⟨g, 1, 1, 0⟩ m.mirror))) = red (Dense.markedPointValue Λ.F Y.toRules g m) := by
    refine (leaves_incl_down_eq_red_lim γ (Λ.isKnown.val _ _ _)).trans (congrArg (fun X => red (Λ.F.limit.lim fun _ => X)) ?_)
    simpa [Rules.member, Member.problem, mul_assoc] using (Y.val_eq (Near.mirror (B := m.g * g) (s := m.leg 1) (w := m.leg 0))).symm
  have j := (Far.Chart.isSurface (Λ.system_member m).choose_spec Y.countable Λ.disjoint fun _ => Λ.F.on_member ..).continuous n
  have k : Continuous fun g => Dense.markedPointValue Λ.F Y.toRules g m :=
    Λ.F.limit.diagPoint.continuous.comp <| by
      simpa [Function.comp_def, Rules.member, Member.problem] using
        (Y.continuous 0).comp (by fun_prop : Continuous fun g => (m.g * (g * Lattices.fricke), m.leg 0, m.leg 1))
  refine ⟨_, ⟨(j.dist (by fun_prop)).measurable, by fun_prop, fun _ => dist_nonneg, l⟩, fun g => le_of_eq ?_⟩
  exact (Λ.leaves.field.incl.dist_eq ..).symm.trans (congrArg₂ _ ((shows_marked ..).jet g n) (by simp [← a]))

@[reducible] def toLeaves : Leaves S Y F₀ :=
  haveI := Λ.constants.fibres_isRich.isRich_lin
  { E := Λ.field.fibres.lin
    𝔽 := Λ.leaves.field.lin
    isRich_field₂ := isRich_lin_of_galois Λ.leaves.galois Λ.rich
    up := Λ.field.fibres.incl
    down := Λ.down
    line := _
    leaf := Λ.leaves.leaf
    frame := Λ.P.frame
    sites_frame := Λ.P.sites_frame
    known := Λ.known
    honest := leafFibreEmbedding γ
    up_eq_red_lim_const := fibres_incl_eq_red_lim γ
    known_val := Λ.isKnown.val
    known_polys := Λ.isKnown.polys
    known_kernel := Λ.isKnown.kernel
    Has := Λ.Has
    copy := Has.copy
    mul := Has.mul
    on_kernel := Has.on
    member := Λ.member
    has_member := Λ.has_member
    sites_member _ := rfl
    r_member m g := by
      change 1 - limUnder atTop (fun _ => rk (Λ.F.member ..)) = _
      simp only [Far.rk_member, tendsto_const_nhds.limUnder_eq]; norm_num
    degree_member m := hasDegree (Λ.pair_single Λ.finite m) (inBasis_single ..) _ _ _ _ _ (by rw [sys_single]; norm_num [Members.sys, exc])
      (sys_single (S := S) m ▸ degreeLe_member m)
    dist_member {m m' ω} h g z := by
      rw [← Λ.leaves.field.incl.dist_eq]
      refine (congrArg₂ dist ((Λ.has_value m).incl_fn ..) ((Λ.has_value m').incl_fn ..)).trans_le ?_
      have k (z) : dist (Λ.F.value Y.toRules z m) (Λ.F.value Y.toRules z m') ≤ ω := Λ.F.limit.dist_lim_le ((Λ.F.tendsto_primes.eventually h).mono fun _ h => h _)
      unfold Cover.along Cover.fnOf; split
      exacts [(dist_self _).trans_le (dist_nonneg.trans (k fun _ => (1, 0))), ((red (K := Λ.F.K)).dist_le ..).trans (k _)]
    steady m n _ := steady γ m n
    share h Z _ := (h.hasPencils γ.long).share Z
    hull h _ _ u v Z _ := (h.hasPencils γ.long).hull u v Z
    minimiser h Z _ l _ := (h.hasPencils γ.long).minimiser Z l
    swaps h Z g ε e := by
      obtain ⟨Ξ, m, p, a, b⟩ := h.exists_swap (Λ.field.fibres.incl_mem Z) g e
      obtain ⟨Ξ, rfl⟩ := Λ.field.fibres.exists_incl m
      exact ⟨Ξ, SubField.isPacking_of_emb _ p, by rwa [← Λ.field.fibres.incl.dist_eq, map_turn, SitedFieldEmbedding.map_perm], b⟩ }

theorem hasShare (k : Λ.Has O A X) (h : Λ.Pair N X.sites φ ψ) (x : Λ.Shows (N.inBasis Y Λ.f ψ) X) {Z} (o : On Λ.P.low.sitesᶜ Z) :
    HasShare Λ.P.points (fun g k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (Λ.leaves.field.incl (Λ.down Z)) (F₀.gauss.share (red <| A ·) (Λ.field.fibres.incl Z)) := fun ε e => by
  have p : 0 < ε / 3 := by positivity
  filter_upwards [(h.snd.long R X.disjoint).near_jets p, X.eventually_leafShare p] with n a b
  filter_upwards [a, eventually_gt_atTop 0] with m a m0
  refine (Mostly.near_trans (δ := ε / 3) (a.of_le fun g => ?_) ((b _ (Λ.down.on o)).near_trans ((k.hasPencils γ.long).share Z p))).of_le fun _ => le_rfl
  rw [excess_fibre_eq_relations (κ := Fin n) ((h.snd.long R X.disjoint).on g) (Λ.leaves.field.incl.on (Λ.down.on o)) (evenly_nonneg n m) (by simp [mass_evenly _ m0]),
    ← Λ.leaves.field.incl.excess_hom_eq, x.jet, ← sub_div, abs_div, n.abs_cast]
  gcongr
  simpa [Real.dist_eq] using dist_excess_le_dist ((Λ.leaves.field.incl (Λ.down Z)).pow (Fin n)) _ _

theorem nonempty_basis (h : Λ.Pair N T φ ψ) (d : Disjoint Λ.P.low.sites T) (x : Λ.leaves.Has (N.inBasis Y Λ.f ψ)) {α : Type} [Fintype α] {M : α → F₀.K.Mod Unit}
    (act : φ.act (ball 0) = univ.sup M) (mem : ∀ a, Λ.field.mods (M a)) (lies : ∀ a, Lies T (M a)) : Nonempty ((toLeaves γ).Basis f₀ N M) := by
  obtain ⟨B, s⟩ := h.snd.system R d
  have on (z) := h.snd.on_kernel (on_value R _ z)
  have shows := shows_marked x s h.finite.countable d on
  have has : Λ.Has N.sys (N.inBasis Y f₀ φ) (x.marked s h.finite.countable d on) := ⟨N, φ, ψ, h, N.gives, rfl, shows⟩
  let U (a) := ball 0 ⊓ φ.submodulePreimage (M a)
  have u (a) : Λ.field.mods (U a) := Class.inf _ (by simp) (by rw [preact_eq_relPreimage]; exact Class.relPreimage _ (Class.submoduleClass_sub h.mem) (mem a))
  have l (a) : Lies T (U a) := by unfold U; rw [preact_eq_relPreimage]; sites [h.fst.on, lies a]
  choose Z z using fun a => Λ.field.fibres.exists_incl (Λ.twists.fibres_fib (u a))
  refine ⟨φ, act, _, has, h.fst.on, hasDegree h rfl x s _ d on, Z, fun a => Λ.field.fibres.incl.on_iff.1 (z a ▸ Lies.fib (l a)),
    fun a => (z a).trans (by rw [← fib_inf_ball (φ.submodulePreimage _), inf_comm]), fun {b m o δ β} _ V p deg exp le η e => ?_⟩
  have d₀ : Disjoint Λ.P₀.sites T := Λ.sites_eq ▸ d
  have k (a) : HasExponent (fun g k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (Λ.valued.mod (U a)) (o a ·) (δ a) := by
    have := (γ.long.dense N (d₀.mono_right h.fst.sites)).hasExponent (δ := δ a) (Y := U a) (On.compl h.fst.on d₀) h.fst.le h.fst.ge (by sites [l a]) inf_le_left (exp a).1 (exp a).2.1
      (by rw [act_inf_preact, act, inf_of_le_right (le_sup (mem_univ a))]; exact (exp a).2.2)
    have e (t g k) : len (Λ.valued.mod (U a)) (ball t ⊔ sub (N.inBasis Y Λ.f ψ (Λ.F.fixed g k))) = len (U a) (ball t ⊔ sub (N.inBasis Y f₀ φ (F₀.fixed g k))) := by
      have ⟨i, j⟩ := h.fixed g k
      rw [← Λ.valued.len_mod (u a) (Class.sup _ (Class.submoduleClass_ball t) (Class.submoduleClass_sub i)) (by unfold U; within), PHom.map_sup _ (Class.submoduleClass_ball t) (Class.submoduleClass_sub i),
        Λ.valued.mod_ball, Λ.valued.mod_sub i, ← j]
    simp only [HasExponent, e]; exact this
  obtain ⟨n, c, a₁, a₂, a₃, a₄, a₅⟩ := exists_degrees x s h.finite.countable d on (m := m) (Z := fun k a => Λ.down (V k a)) (h.snd.long R d) (longDegree h d p deg) p (sharp h d).2
    (by simpa [has.rank γ] using hasShare γ has h shows (Class.top _))
    (fun a => by simpa using (Λ.valued.mod_le_iff (u a) (Class.submoduleClass_ball 0)).2 inf_le_left) (fun a => ⟨T, d.symm.subset_compl_right, h.finite.countable, fun g f => by
      rw [← Λ.valued.mod_move g (u a), Lies.fixed (l a) f]⟩)
    (fun a g => (exp a).2.1 g) k (fun k a => Λ.down.on (le k a).1)
    (fun k a => by rw [Λ.valued.fib_mod (u a), ← z, ← incl_down]; exact Λ.leaves.field.incl.mono (Λ.down.mono (le k a).2)) (fun k a => hasShare γ has h shows (le k a).1) e
  have : 0 ≤ ∑ a, δ a := sum_nonneg fun a _ => le_of_forall_pos_le_add fun ε e =>
    let ⟨_, h⟩ := (k a ε e).exists; h.le_of_long (.of_forall fun _ => div_nonneg (sum_nonneg fun _ _ => len_nonneg ..) (by simp)) le_rfl
  exact ⟨n, c, a₁, a₂, a₃, a₄, fun k => (a₅ k).of_le fun g => le_of_eq (by rw [Hom.map_finsetSup]; rfl)⟩

end RankTwoForms.Integers.Link
