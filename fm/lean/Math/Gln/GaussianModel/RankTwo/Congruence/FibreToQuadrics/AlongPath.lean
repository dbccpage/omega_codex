import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.GaussFibre
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Models.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.Main
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ReducedMeans
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Planes Points Descent Heights.Complete Filter Topology Join
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒱 : Ultrafilter I}

namespace Join
variable {k K : Lin} [Tensor k] [Tensor K]

theorem graphIso_of_onto {R : k.Sub (ι ⊕ ι)} (r : rk R = Nat.card ι) (a : R.map .fst = ⊤) (b : R.map .snd = ⊤) : GraphIso R ⊥ ⊤ ⊥ ⊤ := by
  have s : R.comap .inr = ⊥ := by simpa [a, r] using PSpec.rk_comap_fst_inf R ⊤
  exact ⟨a, by simpa using (GraphIso.mk a rfl b s).rk_sub, b, s⟩

theorem graphIso_graph {a : k.Map ι ι} (h : Function.Bijective a) : GraphIso a.graph ⊥ ⊤ ⊥ ⊤ :=
  graphIso_of_onto a.rk_graph a.graph_total (relImage_top a.graph ▸ a.surjective_iff.1 h.2)

theorem point_relImage (x : Point k K) {R : k.Sub (ι ⊕ ι)} (h : GraphIso (x R) ⊥ ⊤ ⊥ ⊤) (X) : (x R).relImage (x X) = x (R.relImage X) := by
  have top (m : Mat _ ι) (e : (x R).map m = ⊤) : R.map m = ⊤ := eq_of_le_of_rk_le le_top (by simpa [e] using rk_mono (x.map_le R m))
  have i := graphIso_of_onto (by simpa [h.source, h.slack] using PSpec.rk_comap_fst_inf (x R) ⊤) (top _ h.source) (top _ h.target)
  exact (x.eq_of_ge (x.relImage_le (by simp [i.source]) (by simp [h.slack])) (by simp [h.rk_relImage, i.rk_relImage])).symm

theorem map_eq_top [ValuedField K] {δ e : I → ℝ} (V : ValuedProd 𝒱 (fun _ => K) δ) (p : ∀ᶠ i in 𝒱, 0 < δ i) (t : Tendsto e 𝒱 (𝓝 0)) (R : I → K.Sub ι) [HasLim R]
    {m : Mat ι Unit} (h : ∀ᶠ i in 𝒱, ball (e i * δ i) ≤ (lat (R i)).map m) : (V.redPoint (ulim 𝒱 R)).map m = ⊤ := by
  refine eq_of_le_of_rk_le le_top (le_of_forall_pos_le_add fun ε q => ge_of_tendsto ((tendsto_shallow V m R).add_const ε) (eventually_depths.2 ?_))
  filter_upwards [eventually_mem_nhdsWithin] with s (s0 : 0 < s)
  filter_upwards [p, h, t.eventually_le_const s0, t.eventually_le_const (mul_pos s0 q)] with i p h a b
  have := map_le_ball m (lat_le_ball (R i))
  have l := len_mono_left h (ball (s * δ i))
  rw [len_ball_ball (by gcongr)] at l
  rw [← sub_le_iff_le_add, test, le_div_iff₀ (by positivity)]
  simp at l ⊢; nlinarith

end Join

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {ℋ : Huge L S} {H : ℝ → ℝ} {φ : Lattices.Lat → ℝ} {v v' c : ℝ} {F : FarLegs R Θ H}
  {𝒦 : Kinds φ} {y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit} {M : DegreeOneModuleWithFarModel F.toCoeff v} {E : BoundedBasesWithSubsystem ℋ 𝒦 y v'} {P : Arithmetic.Path W}
  {B : P.Chosen R (Canonical R)} {d : P.I → ℝ}
set_option linter.unusedSectionVars false

theorem BoundedBasesWithSubsystem.Over.exists_deep [ValuedLimits] (O : E.Over P) (A : B.Residue Q d) (big : Tendsto d P.𝒰 atTop) (unit : P.HasUnit Q c) :
    ∃ (θ : _) (V : ValuedProd P.𝒰 O.K θ) (x : Point V.K.Res O.limit.K) (deep : SitedFieldEmbedding A.k V.K.Res),
      (∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), x (V.redPoint X) = O.limit.point X) ∧
      (∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), x (deep X) = O.emb (A.spec.point X)) ∧
      ∀ ⦃ι : Type⦄ [Finite ι] (X : P.I → L.Sub ι) [HasLim X], deep (A.red (ulim P.𝒰 X)) = V.redPoint (ulim P.𝒰 fun i => O.point i (red (E.emb (ℋ.old (X i))))) := by
  have top := big.atTop_mul_pos unit.pos unit.tendsto
  have pos := top.eventually_gt_atTop 0
  obtain ⟨V, -⟩ := exists_valuedProd P.𝒰 O.K pos
  obtain ⟨x, hx⟩ := V.exists_rescale_red (t := fun i => Tests.of (O.K i)) O.limit (.of_forall fun _ => Tests.mono_of) (by simp) (by simpa using top)
  replace hx ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι) : x (V.redPoint X) = O.limit.point X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; exact hx X
  let w (i) := ((O.point i).comp ((red.comp (E.emb.comp ℋ.old).toPoint).toPPoint ⊤) fun _ _ _ _ => O.old_mem _).total
  obtain ⟨deep, h⟩ := Arithmetic.ArithmeticSynthesis.Onto.exists_emb A.dense (y := V.redPoint.comp (.uprod P.𝒰 w)) fun ι κ _ _ m X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have t := tendsto_shallow V m fun i => w i (X i)
    rw [← Point.uprod_ultralimit] at t
    refine tendsto_nhds_unique t (tendsto_map' (Arithmetic.ArithmeticSynthesis.tendsto_means A.isReduction ?_ tendsto_id m X fun h p ε e => ?_))
    · filter_upwards [big.eventually_ge_atTop 0, unit.eventually_pos] with i a b using mul_nonneg a b.1.le
    filter_upwards [O.test, pos, unit.eventually_pos] with i t q u
    refine (dist_eq_zero.2 (.trans ?_ (t _ (mul_pos p q) m (X i)).symm)).trans_lt e
    have := u.2
    unfold Arithmetic.ArithmeticSynthesis.meanAt testAt; congr! 4; field_simp
  have h' ⦃ι : Type⦄ [Finite ι] (X : P.I → L.Sub ι) [HasLim X] : deep (A.red (ulim P.𝒰 X)) = V.redPoint (ulim P.𝒰 fun i => w i (X i)) := by
    rw [h, ← Point.uprod_ultralimit]; rfl
  have : x.comp deep.toPoint = O.emb.toPoint.comp A.spec.point := Arithmetic.ArithmeticSynthesis.Onto.ext A.dense fun ι _ X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    exact congr(x $(h' X)).trans ((hx _).trans (congr(O.emb $(A.spec_red _)).trans (O.emb_lim X)).symm)
  exact ⟨_, V, x, deep, hx, fun _ _ X => congr($this X), h'⟩

namespace Huge.Limit
variable {Λ : ℋ.Limit 𝒦 y M}

theorem Bases.takes {u : I → F.I} {g : ∀ i, E.K.Res.Map Unit (Fin (Λ.n (u i)))} (b : Λ.Bases E 𝒱 g) (t : Tendsto u 𝒱 F.𝒰) {T} (N : Normal S T) (sub : b.sites ⊆ T)
    {X : F.I → ℋ.K.Sub Unit} [HasLim X] {δ ε} (h : M.M.Takes (Λ.valued.lim X) N.fn δ) (p : 0 < ε) :
    ∀ᶠ i in 𝒱, ∃ J, exc (red ((b.map i).preimage (E.emb (X (u i))))) J ≤ ε ∧ (ℋ.surface.g fun z => exc ((g i).image J) ((red (E.kernel (Λ.k (u i)) z) ⊔
      red (E.emb (N.eval (nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s (u i))) (((ℋ.Q.turn Λ.t).near (Λ.s (u i))).value z)))).pow _)) ≤ (δ + ε) * (Λ.n (u i) * (y (Λ.k (u i))).1.rank) := by
  obtain ⟨η, ⟨two, small⟩, m⟩ : ∃ η : ℝ, (η + η < ε ∧ δ + η + (1 - η) * η < (1 - η) ^ 2 * (δ + ε)) ∧ η ∈ Set.Ioo 0 1 := by
    refine (Eventually.and (nhdsWithin_le_nhds (Eventually.and ?_ ?_)) (Ioo_mem_nhdsGT one_pos)).exists <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have o (i z) := N.on_eval (nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i)) (((ℋ.Q.turn Λ.t).near (Λ.s i)).on_value z)
  have k := exists_subspace (Λ.takes h) (Λ.values N) (fun i z => On.mono (o i z) (Set.compl_subset_compl.2 (b.subset.trans sub))) m
  rw [Λ.filter, eventually_depths] at k
  obtain ⟨s, k, s0⟩ := (k.and eventually_mem_nhdsWithin).exists
  have q := sub_pos.2 m.2; have δ0 := M.M.nonneg h; have η0 := m.1
  filter_upwards [t.eventually k, t.eventually Λ.rank, t.eventually Λ.depth, b.adapted, b.tendsto.eventually_le_const m.1,
    b.tendsto.eventually_le_const (mul_pos q s0)] with i ⟨D, near, share⟩ rank depth ad e₁ e₂
  obtain ⟨J, near', share'⟩ := ad.share D fun z => On.mono (o (u i) z) (Set.compl_subset_compl.2 sub)
  refine ⟨J, ?_, le_of_mul_le_mul_left ?_ (pow_pos q 2)⟩
  · grw [excess_triangle₄ _ (red ((b.map i).preimage (E.emb D))), near', red.excess_spec_le, Lin.Map.excess_preimage_le₄, E.emb.excess_hom_eq, near, e₁, two]
  have ρ := (Λ.target.pos _).trans_le rank; have e0 := b.pos i
  have δ1 := (one_div_pos.2 (one_pos.trans_le (𝒦.one_le _))).trans_le depth.1
  have bd {θ} (p : 0 < θ) (C : ℋ.Q.P → _) : Bdd fun z => excMod θ D (C z) := .of_le (fun _ => excMod_nonneg ..) fun _ => excMod_le_rk ..
  rw [← mul_assoc] at share
  grw [Weight.mono' _ (bd (mul_pos e0 δ1) _) (bd (mul_pos (mul_pos q s0) δ1) _) fun _ => excMod_mono _ _ (by gcongr), e₁] at share'
  · grw [← mul_assoc _ (δ + ε), ← small, sq, mul_assoc, share', mul_add, share, rank]; linarith
  exact Weight.nonneg _ fun _ => exc_nonneg ..

variable (Λ) {u : P.I → F.I} (t : Tendsto u P.𝒰 F.𝒰) (same : P.σ = F.σ ∘ u) {A : B.Residue Q d} {e : F.Hom A.toCoeff}
  (he : ∀ (ι : Type) [Finite ι] (X) (Z : F.I → L.Sub ι) [HasLim Z], F.incl X = ulim F.𝒰 Z → e.emb X = A.red (ulim P.𝒰 fun i => Z (u i)))

abbrev along : Along ℋ 𝒦 y B where
  k i := Λ.k (u i)
  n i := Λ.n (u i)
  s i := Λ.s (u i)
  t := Λ.t
  tendsto_t := same ▸ Λ.tendsto_t.comp t
  unit := M.Y.unit
  pos := M.Y.pos
  tendsto_k := Λ.tendsto_k.comp t
  tendsto_s := same ▸ Λ.tendsto_s.comp t
  tendsto_r := same ▸ Λ.tendsto_r.comp t
  tendsto_unit := Λ.unit.comp t
  const C := by
    obtain ⟨Z, z, h⟩ := exists_ultralimit_eq (F.incl (F.f C))
    obtain ⟨⟨_, c, o⟩, _, c', o'⟩ := And.intro (HasLim.exists_on Z) (exists_on C)
    have : HasLim fun i => nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i) C := .of_on c' fun _ => SitedFieldEmbedding.on _ o'
    refine ⟨fun i => Z (u i), .of_on c fun _ => o _, ?_, Metric.tendsto_nhds.2 fun ε p => ?_⟩
    · rw [ValuedLimit.lim, ← A.spec_red, ← he _ _ _ h.symm]; exact congr(A.spec.point ($e.comm C)).trans congr($A.spec.comm C)
    have eq : (Λ.valued.lim fun i => ℋ.old (Z i)) = M.K.f C := by simpa [← h, ← M.far.comm] using Λ.far (F.f C)
    have k := (Λ.valued.stages.const.dist (Λ.const C ▸ Λ.valued.rep _) (eq ▸ Λ.valued.rep _)).eventually_lt_const (by simpa using p) |>.and Λ.valued.pos
    rw [Λ.filter, eventually_depths] at k
    filter_upwards [t.eventually k.exists.choose_spec] with i ⟨l, p⟩
    rw [← distMod_eq_dist _ _ p] at l
    simpa using (dist_red_le_distMod _ _ p).trans_lt l

theorem nonempty_at [ValuedLimits] (valid : ∀ k, (y k).1.Valid) (big : Tendsto d P.𝒰 atTop) (unit : P.HasUnit Q c) {g : ∀ i, E.K.Res.Map Unit (Fin (Λ.n (u i)))}
    {T : Set Site} (cT : T.Countable) (og : ∀ i, On T (g i).graph) (range : ∀ᶠ i in P.𝒰, (g i).range ≤ (red (E.Z (Λ.k (u i)))).pow _) {ψ θ}
    (h : ∀ T : Set Site, T.Countable → Nonempty (E.HasType (Λ.along t same he) g T ψ θ)) : Nonempty (M.At e A.spec ψ θ) := by
  obtain ⟨b⟩ := Λ.nonempty_bases E t g valid cT og range
  obtain ⟨O⟩ := h _ b.countable
  have pos := t.eventually (Λ.depth.mono fun _ h => (one_div_pos.2 (one_pos.trans_le (𝒦.one_le _))).trans_le h.1)
  obtain ⟨V, -⟩ := exists_valuedProd P.𝒰 (fun _ => E.K) pos
  have pull {ι : Type} [Finite ι] (X : F.I → ℋ.K.Sub ι) [HasLim X] : HasLim fun i => X (u i) := let ⟨_, c, o⟩ := HasLim.exists_on X; .of_on c fun _ => o _
  obtain ⟨x₁, h₁⟩ := exists_point_factor Λ.valued.point (V.redPoint.comp ((E.emb.upow P.𝒰).comp (FieldUltraproduct.reindex _ t)).toPoint) Λ.valued.surjective fun ι κ _ _ m X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have t' : Tendsto (Prod.map id u) (depths P.𝒰 (𝓝[>] 0) (Λ.δ ∘ u)) Λ.valued.l := tendsto_iff_eventually.2 fun _ m => by
      rw [Λ.filter, eventually_depths] at m; exact eventually_depths.2 (m.mono fun _ h => t.eventually h)
    simpa using (tendsto_nhds_unique_of_eventuallyEq (tendsto_shallow V m fun i => E.emb (X (u i))) ((Λ.valued.test m X).comp t')
      ((t'.eventually Λ.valued.pos).mono fun j p => by simpa using E.scales.test_eq m _ p)).le
  replace h₁ {ι : Type} [Finite ι] (X : F.I → ℋ.K.Sub ι) [HasLim X] : x₁ (Λ.valued.point (ulim F.𝒰 X)) = V.redPoint (ulim P.𝒰 fun i => E.emb (X (u i))) := by simp [h₁]
  obtain ⟨x₂, h₂⟩ := V.exists_point_res pos
  replace h₂ {ι : Type} [Finite ι] (X : P.I → E.K.Sub ι) [HasLim X] : x₂ (V.redPoint (ulim P.𝒰 X)) = ulim P.𝒰 fun i => red (X i) := h₂ X
  have := O.rich.isRich_lin
  obtain ⟨U, inj, new⟩ := Site.exists_new ℕ O.Y.countable
  obtain ⟨s⟩ := nonempty_retraction O.field.incl (Set.countable_range U) (Set.infinite_range_of_injective inj)
  have off : Disjoint O.Y.sites (.range U) := Set.disjoint_right.2 (Set.forall_mem_range.2 new)
  obtain ⟨_, V', x₄, deep, h₄, comm, h₃⟩ := O.exists_deep A big unit
  have oa (i) : On O.Y.sites (b.map i).graph.relSymm := Class.relSymm _ (On.mono (b.on_map i) O.sites)
  have := HasLim.of_on O.Y.countable oa; have := HasLim.of_on O.Y.countable O.on_basis
  have mem {a : E.K.Map Unit Unit} (l : a.act (ball 0) ≤ ball 0) {x} (m : x ∈ (ball 0 : E.K.Mod Unit)) : (lat a.graph.relSymm).Rel (sub.onMap a x) x :=
    ⟨(by simp [Hom.map_graph] : (sub a.graph.relSymm).Rel _ _), by rw [← ball_prod]; exact mem_prod.2 ⟨l ((mem_act _).2 ⟨x, m, rfl⟩), m⟩⟩
  have ia : GraphIso (V.redPoint (ulim P.𝒰 fun i => (b.map i).graph.relSymm)) ⊥ ⊤ ⊥ ⊤ := by
    refine graphIso_of_onto ((V.redPoint.rk_eq _).trans (tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp))) ?_ ?_ <;>
      refine map_eq_top V pos b.tendsto _ ((b.adapted.and pos).mono fun i ⟨a, p⟩ x m => ?_)
    · obtain ⟨x, m', rfl⟩ := (mem_act _).1 (a.near.1 m); exact mem_map_fst.2 ⟨_, mem a.near.2 m'⟩
    · exact mem_map_snd.2 ⟨_, mem a.near.2 (ball_le_ball (mul_pos (b.pos i) p).le m)⟩
  refine nonempty_at_retract M e A.spec x₁ x₂ (s.upow P.𝒰) (.uprod P.𝒰 fun i => (O.point i).toPoint) V'.redPoint x₄ deep O.scales (fun ι _ X => ?_) comm O.M
    (b.subset.trans O.sites) off Λ.source O.source O.unit (V.redPoint.on (on_ultralimit (.of_forall oa))) (on_ultralimit (.of_forall O.on_basis)) ia ?_
    (fun J A δ oJ o k => ?_) O.spread O.degrees
  · obtain ⟨Z, _, h⟩ := exists_ultralimit_eq (F.incl X)
    have : HasLim fun i => Z (u i) := let ⟨_, c, o⟩ := HasLim.exists_on Z; .of_on c fun _ => o _
    choose C c using fun i => O.field.exists_incl (O.old_mem (Z (u i)))
    have : HasLim C := let ⟨_, t, o⟩ := HasLim.exists_on Z; .of_on t fun i => O.field.incl.on_iff.1 (c i ▸ red.on (E.emb.on (ℋ.old.on (o _))))
    refine ⟨ulim P.𝒰 C, ?_, ?_⟩
    · rw [← Λ.far, ← h, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, h₁, h₂]; simp only [c]
    · rw [he _ _ _ h.symm, h₃, Point.uprod_ultralimit]; simp only [← c]; rfl
  · have i (i) := graphIso_graph (O.bijective i)
    exact graphIso_of_onto (tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp)) (by simp) (by rw [← ultralimit_map₂]; simp only [(i _).target, ultralimit_top₂])
  obtain ⟨X, _, rfl, oX⟩ := Λ.valued.exists_lim s.countable oJ
  have oJ (i) := red.on (Class.relImage _ (On.mono (oa i) off.subset_compl_right) (E.emb.on (oX (u i))))
  have := s.hasLim oJ
  rw [Valued.lim, h₁, point_relImage _ ia, ← ultralimit_relImage, h₂, s.retractionUltrapower_ultralimit _ oJ, Point.uprod_ultralimit, ← ultralimit_relImage, h₄]
  exact O.takes s _ off oJ o fun N ε p => by
    simpa only [relImage_relSymm, Lin.Map.preimage] using
      b.takes t N O.sites (M.M.mono k le_rfl (On.mono N.on_fn (Set.compl_subset_compl.2 (b.subset.trans O.sites))) le_rfl) p

end Huge.Limit
end RankTwoForms.Congruence
