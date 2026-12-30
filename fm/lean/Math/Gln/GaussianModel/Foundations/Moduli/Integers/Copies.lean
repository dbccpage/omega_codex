import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth
import Gln.GaussianModel.Foundations.Moduli.Integers.TypeLaw
import Gln.GaussianModel.Foundations.Moduli.Integers.Fields
import Gln.GaussianModel.Foundations.Moduli.Integers.CurvesMeet

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Lin.Sub Filter Topology Galois Set Tripod SmoothCurve GaussianFoundations.Flow Integers Places MeasureTheory
open Nullstellensatz (exists_fUltra)
variable {L₀ L K : Lin} [World L₀] [World L] [Sheaves L] [Places L] [Tensor K] {ι : Type} [Finite ι] {Θ : Theta L₀} {X : L.Sub ι}

theorem Orbits.exists_seq [Tripod.Theory] {c : SmoothCurve L} {I : Type} {ι : I → Type} [∀ i, Finite (ι i)] {l : Filter I} [l.NeBot]
    {S : ∀ i, TripodQuotientFamily L (ι i)} (O : Orbits c l S) : ∃ (s : ℕ → I) (O' : Orbits c atTop fun j => S (s j)), (∀ j, (S (s j)).Over c.Alg) ∧
      ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃x : c.Valued Ω⦄, O.Has x → O'.Has x ∧ Tied atTop l (fun j => (S (s j)).value (x ·)) fun i => (S i).value (x ·) := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  choose s alg near self using fun j => (O.over.and ((O.uniform (pos j)).curry.and (O.uniform (pos j)).diag_of_prod)).exists
  have small {δ : ℝ} (d : 0 < δ) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const d
  have refl {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (h : O.Has x) := Tied.mk (Tripod.hasPackings x) (O.cauchy h) (O.cauchy h) (O.cauchy h)
  have uniform {ε : ℝ} (e : 0 < ε) : ∀ᶠ i in atTop ×ˢ atTop, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃x : c.Valued Ω⦄, O.Has x →
      ((S (s i.1)).value (x ·)).Close ε ((S (s i.2)).value (x ·)) := by
    obtain ⟨δ, d, chain⟩ := Tied.exists_close e
    filter_upwards [(small d).prod_mk (small d)] with i ⟨a, b⟩ Ω _ _ x h
    exact chain (refl h) ((self _ h).mono (pos _) a) ((self _ h).mono (pos _) b) ((near _).mono fun _ k => (k h).mono (pos _) a)
      ((near _).mono fun _ k => (k h).mono (pos _) b)
  have tied {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (h : O.Has x) : Tied atTop l (fun j => (S (s j)).value (x ·)) fun i => (S i).value (x ·) := by
    refine ⟨(refl h).1, fun _ e => (uniform e).mono fun _ k => k h, O.cauchy h, fun ε e => ?_⟩
    obtain ⟨δ, d, chain⟩ := Tied.exists_close e
    filter_upwards [(small d).prod_mk ((O.cauchy h δ d).curry.and ((O.cauchy h).self d))] with i ⟨a, b, b'⟩
    exact chain (refl h) ((self _ h).mono (pos _) a) b' ((near _).mono fun _ k => (k h).mono (pos _) a) b
  exact ⟨s, ⟨O.Has, .of_forall alg, O.shift, uniform, fun ξ h =>
    (((tied h).trans (O.tied h ξ)).trans ((tied (O.shift ξ h)).rescale (Real.exp_pos ξ)).symm).same⟩, alg, fun _ _ _ _ h => ⟨h, tied h⟩⟩

section
variable {c : SmoothCurve L} {P : SubField L} (θ : PartialFieldEmb P L) {Ω : Lin} [Tensor Ω]

def Mimics (x : c.Valued K) (y : c.Valued Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, P X → P Y → rk (x (θ X) ⊓ x (θ Y)) = rk (y X ⊓ y Y)

def Orbits.copy [ByRanks] {I : Type} {ι : I → Type} [∀ i, Finite (ι i)] {l : Filter I} {S : ∀ i, TripodQuotientFamily L (ι i)} (O : Orbits c l S)
    (alg : ∀ i, (S i).Over P.toClass) (le : P ≤ c.field) (into : P ≤ θ.preimage c.field)
    (flow : ∀ ξ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P (c.flow ξ X) ∧ θ (c.flow ξ X) = c.flow ξ (θ X)) :
    Orbits c l fun i => (S i).image (θ ·) :=
  have emb {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] {x : c.Valued K} {y : c.Valued Ω} (h : Mimics θ x y) :=
    exists_emb_of_type (P := P) (y.restrict bot_le bot_le le) (x.comp (.ofPEmb θ.toPartialRankEmbedding bot_le θ.map_perm)
      (fun _ _ _ m => ((bot_le : ⊥ ≤ θ.toPHom.preimage c.C.toClass) m).2) fun _ _ _ m => (into m).2) fun a b => h a b
  { Has x := ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (y : c.Valued Ω), O.Has y ∧ Mimics θ x y
    «over» := .of_forall fun i => (alg i).image θ.toPHom fun _ m => (into m).2
    shift ξ := fun ⟨Ω, _, _, y, h, m⟩ => ⟨Ω, _, ‹_›, _, O.shift ξ h, fun _ _ X Y a b => by
      simpa only [shift_apply, (flow ξ a).2, (flow ξ b).2] using m (flow ξ a).1 (flow ξ b).1⟩
    uniform e := by
      obtain ⟨δ, d, close⟩ := close_map e
      filter_upwards [O.uniform d] with i k K _ _ x ⟨Ω, _, _, y, h, m⟩
      obtain ⟨F, σ, e⟩ := emb m
      have := (close σ ((alg _).value_in fun _ m => (e m).1) ((alg _).value_in fun _ m => (e m).1)).1 (k h)
      rwa [(alg _).map_value σ.toPHom fun _ => e, (alg _).map_value σ.toPHom fun _ => e] at this
    rescale {K _ _ x} ξ := fun ⟨Ω, _, _, y, h, m⟩ ε e => by
      obtain ⟨δ, d, close⟩ := close_map e
      obtain ⟨F, σ, e⟩ := emb m
      filter_upwards [O.rescale ξ h δ d] with i k
      have := (close σ ((alg _).value_in fun _ m => (e m).1) (((alg _).value_in fun _ m => (e (flow ξ m).1).1).rescale _)).1 k
      rwa [(alg _).map_value σ.toPHom fun _ => e, Rough.map_rescale, (alg _).map_value σ.toPHom fun _ m =>
        (e (flow ξ m).1).imp_right (·.trans (congrArg (x ·) (flow ξ m).2))] at this }

end

theorem isSeparable_chain {Y : ℝ → K.Sub ι} (h : Monotone Y ∨ Antitone Y) : TopologicalSpace.IsSeparable (range Y) := by
  have iso : Isometry fun X : range Y => rk X.1 := .of_dist_eq <| by
    rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
    have k {X Y : K.Sub ι} (l : X ≤ Y) : dist (rk X) (rk Y) = dist X Y := by rw [dist_of_le l, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
    obtain l | l : Y s ≤ Y t ∨ Y t ≤ Y s := h.elim (fun h => (le_total s t).imp (h ·) (h ·)) fun h => (le_total t s).imp (h ·) (h ·)
    exacts [k l, (dist_comm ..).trans ((k l).trans (dist_comm ..))]
  have := iso.isEmbedding.secondCountableTopology
  exact .of_subtype _

variable [HasCopies L₀] (R : SpecZ L Θ)

theorem exists_copies : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (c : I → Copy L L₀),
    (∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ᶠ i in 𝒰, (c i).dom X) ∧ ∀ {ι : Type} [Finite ι] (X : L₀.Sub ι), ∀ᶠ i in 𝒰, c i (R.ext X) = X := by
  have := R.ext.neBot_copies R.keeps R.swaps
  let T := Σ n, L.Sub (Fin n) × L₀.Sub (Fin n)
  choose c h using fun s : Finset T => (s.eventually_all.2 fun t _ => (R.ext.eventually_dom t.2.1).and (R.ext.eventually_fix t.2.2)).exists
  let l := (atTop : Filter (Finset T)) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  have ev (t : T) : ∀ᶠ i : Finset T × ℕ in Ultrafilter.of l, t ∈ i.1 :=
    (((eventually_ge_atTop {t}).prod_inl _).filter_mono (Ultrafilter.of_le l)).mono (by simp)
  refine ⟨_, .of l, inferInstance, (c ·.1), fun {ι} _ X => ?_, fun {ι} _ X => ?_⟩ <;> have e := Finite.equivFin ι
  · exact (ev ⟨_, X.reindex e, ⊥⟩).mono fun i m => (Class.reindex_iff _).1 (h _ _ m).1
  filter_upwards [ev ⟨_, (R.ext X).reindex e, X.reindex e⟩] with i m
  simpa [(Class.reindex_iff _).1 (h _ _ m).1] using congrArg (reindex e.symm) (h _ _ m).2

theorem exists_amalgam (e : PartialFieldEmb (constants L₀) K) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding K Ω) (e' : PartialFieldEmb (constants L) Ω),
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, Neutral X → e' (R.ext X) = j (e X) := by
  classical
  obtain ⟨I, 𝒰, _, c, dom, fix⟩ := R.exists_copies
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra 𝒰 fun _ => K
  let f {ι : Type} [Finite ι] (X : L.Sub ι) i := if (c i).dom X then e (c i X) else ⊥
  have s {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : Families.supported (fun _ => K) (f X) := (exists_on X).imp fun S h => ⟨h.1, fun i => by
    unfold f; split_ifs with d; exacts [e.on ((c i).neutral d n) ((Absolute.copyEmb (c i)).on d h.2), Class.bot _]⟩
  refine ⟨Ω, _, ‹_›, Λ.diagonal, ⟨⟨⟨fun X => Λ.lim (f X), fun {_ _ X Y} a b => ?_, fun m X a => ?_, fun m X a => ?_⟩, fun {_ _ X} a => ?_⟩, fun g X a => ?_⟩,
    fun ι _ X n => Λ.lim_congr (s (R.ext.neutral_iff.2 n)) (Families.supported_const _) ?_⟩
  · refine (Λ.lim_congr (s (Neutral.inf a b)) (Families.inf _ (s a) (s b)) ?_).trans (Λ.lim_inf (s a) (s b))
    filter_upwards [dom X, dom Y] with i x y using by simp [f, x, y, (c i).dom.inf x y, (c i).neutral x a, (c i).neutral y b]
  · refine (Λ.lim_congr (s (Neutral.map a)) (Families.map _ (s a)) ?_).trans (Λ.lim_map m (s a))
    filter_upwards [dom X] with i x using by simp [f, x, (c i).dom.map x, (c i).neutral x a]
  · refine (Λ.lim_congr (s (Neutral.comap a)) (Families.comap _ (s a)) ?_).trans (Λ.lim_comap m (s a))
    filter_upwards [dom X] with i x using by simp [f, x, (c i).dom.comap x, (c i).neutral x a]
  · exact tendsto_nhds_unique (Λ.tendsto_rk (s a)) (tendsto_nhds_of_eventually_eq ((dom X).mono fun i x => by simp [f, x, (c i).neutral x a]))
  · refine (Λ.lim_congr (s ((neutral_perm g).2 a)) (Families.perm_mem _ g (s a)) ?_).trans (Λ.lim_perm g (s a))
    filter_upwards [dom X] with i x using by simp [f, x, (c i).dom_perm g x, (c i).map_perm g x, e.map_perm g ((c i).neutral x a)]
  · filter_upwards [dom (R.ext X), fix X] with i x h using by simp [f, x, h]

variable (a : Copy L L₀)

def part : SubField L := ⨅ u : line,
  let T : PartialFieldEmb R.smooth.field L := ⟨R.curve.tr u, fun _ _ _ => R.curve.tr_perm ..⟩
  let b := Absolute.copyEmb a
  agree (b.comp (T.restrict (F := T.preimage (Absolute.domain a)) fun _ _ _ => And.left) fun _ _ _ => And.right)
    ((Θ.cover.act u).comp (b.restrict (F := b.preimage Θ.field) fun _ _ _ => And.left) fun _ _ _ => And.right)

theorem part_apply : R.part a X ↔ R.curve.Alg X ∧ a.dom X ∧ Θ.field (a X) ∧
    ∀ u, a.dom (R.curve.tr u X) ∧ a (R.curve.tr u X) = Θ.cover.act u (a X) := SubField.iInf_apply.trans
  ⟨fun h => ⟨(h 1).1.1.1, (h 1).1.2.1, (h 1).1.2.2, fun u => ⟨(h u).1.1.2, (h u).2⟩⟩, fun ⟨x, d, m, h⟩ u => ⟨⟨⟨x, (h u).1⟩, d, m⟩, (h u).2⟩⟩

theorem part_le : (R.part a).toClass ≤ a.dom := fun _ _ _ m => ((R.part_apply a).1 m).2.1

theorem eventually_part (x : R.curve.Alg X) : ∀ᶠ a in R.ext.copies, R.part a X := by
  have dom := R.ext.eventually_forall_dom (R.curve.continuous_tr X)
  filter_upwards [R.ext.eventually_dom X, R.alg_le_above x, dom, eventually_closed ((dom.and (R.alg_le_above x)).mono fun a h =>
    isClosed_eq (a.emb.continuous h.1 (R.curve.continuous_tr X)) (Θ.cover.act.continuous h.2)) (R.eventually_tr x)] with a d m h k
  exact (R.part_apply a).2 ⟨x, d, m, fun u => ⟨h u, k u⟩⟩

theorem eventually_over {S : TripodQuotientFamily L ι} (h : S.Over R.curve.Alg) : ∀ᶠ a in R.ext.copies, S.Over (R.part a).toClass := by
  have all {Y : ℝ → L.Sub ι} (c : Monotone Y ∨ Antitone Y) (m : ∀ t, R.curve.Alg (Y t)) : ∀ᶠ a in R.ext.copies, ∀ X ∈ range Y, R.part a X :=
    eventually_separable (isSeparable_chain c) (.of_forall fun a => (R.part a).closed ι) (forall_mem_range.2 fun t => R.eventually_part (m t))
  filter_upwards [R.eventually_part h.mem.1, R.eventually_part h.top, all (.inl h.mono) (h.mem.2 · |>.1), all (.inr h.anti_x) (h.mem.2 · |>.2.1),
    all (.inr h.anti_m) (h.mem.2 · |>.2.2)] with a z top A x m
  exact { h with top, mem := ⟨z, fun t => ⟨A _ ⟨t, rfl⟩, x _ ⟨t, rfl⟩, m _ ⟨t, rfl⟩⟩⟩ }

theorem eventually_le {D : Class L} (l : D ≤ R.curve.Alg) (c : D.IsCountable) : ∀ᶠ a in R.ext.copies, D ≤ (R.part a).toClass :=
  have := c.members
  (eventually_countable_forall.2 fun X : D.Members => R.eventually_part (l X.2.2)).mono fun _ h => D.gen_members.ge.trans (Class.gen_le.2 h)

theorem eventually_packings : ∀ᶠ a in R.ext.copies, (R.part a).HasPackings := by
  choose Φ p m using fun n => R.curve.C.ample.packing (Fin (n + 1))
  filter_upwards [eventually_countable_forall.2 fun n => R.eventually_part (R.curve.alg_of_const (m n))] with a h ι _ _
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := ι))
  exact ⟨_, isPacking_comap (p n) (Finite.equivFinOfCardEq e).symm, Class.comap _ (h n)⟩

abbrev copy : PartialFieldEmb (R.part a) L := back R.ext a (R.part_le a)

theorem copy_apply : R.copy a X = R.ext (a X) := rfl

theorem copy_flow (ξ) (m : R.part a X) : R.part a (R.smooth.flow ξ X) ∧ R.copy a (R.smooth.flow ξ X) = R.smooth.flow ξ (R.copy a X) := by
  obtain ⟨x, -, m, h⟩ := (R.part_apply a).1 m
  refine ⟨(R.part_apply a).2 ⟨R.curve.alg_tr _ x, (h _).1, (h _).2 ▸ Θ.cover.act.mem _ m, fun u => ?_⟩, (congrArg (R.ext ·) (h _).2).trans (R.flow_ext m ξ).symm⟩
  simp [h, Θ.cover.act.apply_apply _ _ m]

theorem eventually_mimics : ∀ᶠ a in R.ext.copies, ∀ᶠ x in likely R.primes,
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (y : R.smooth.Valued Ω), Moved R.smooth y ∧ Mimics (R.copy a) (c := R.smooth) (R.curve.place x.2) y := by
  filter_upwards [eventually_countable_forall.2 (eventually_sameMeans R.ext Θ.primes)] with a means
  obtain ⟨d, pos, far⟩ := exists_between (dist_pos.2 (Θ.cover.injective_theta.ne one_ne_zero))
  refine likely_iff.2 (tendsto_nhds_bot_mono' (likely_iff.1 ((R.tendsto_dist_val (Θ.mem 1) (Θ.mem 0)).eventually_const_le far)) fun p => ?_)
  let S := {v : L.Place | d ≤ dist (val v (R.ext (Θ.A 1))) (val v (R.ext (Θ.A 0)))}
  refine (measure_mono fun v => mt fun m => ?_).trans ((means p _ (R.part_le a)).measure_le S)
  rw [image_eq_range, mem_closure_iff_frequently] at m
  obtain ⟨l, _, t⟩ : ∃ l, NeBot l ∧ Tendsto _ l _ := ⟨_, comap_neBot_iff_frequently.2 m, tendsto_comap⟩
  have : Unbounded (l ×ˢ (atTop : Filter ℕ)) := ⟨_, tendsto_snd⟩
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (.of (l ×ˢ (atTop : Filter ℕ))) fun i => Fib i.1.1
  refine ⟨Ω, _, ‹_›, R.smooth.limit Λ fun i => R.curve.place i.1.1,
    .of_ne_top (isRegular_limit _ _ (.of_forall fun _ => R.smooth.isRegular_place _)) fun top => ?_, fun ι _ X Y x y => ?_⟩
  · have per := (top.ge (Subgroup.mem_top (line.real 1))) _ (R.alg_theta 0)
    simp only [R.tr_theta, line.pos_real, zero_add] at per
    exact pos.not_ge (ge_of_tendsto' ((Λ.lim_eq_iff (R.smooth.supported_values _ (R.alg_theta 1)) (R.smooth.supported_values _ (R.alg_theta 0))).1 per) (·.1.2))
  have s {X : L.Sub ι} (x : R.part a X) := R.smooth.supported_values (fun i : S × ℕ => R.curve.place i.1.1) ((R.part_apply a).1 x).1
  exact tendsto_nhds_unique ((tendsto_subtype_rng.1 (tendsto_pi_nhds.1 t ⟨x, y⟩)).comp (tendsto_fst.mono_left (Ultrafilter.of_le _)))
    (Λ.lim_inf (s x) (s y) ▸ Λ.tendsto_rk (Families.inf _ (s x) (s y)) :)

end GaussianFoundations.Moduli.SpecZ
