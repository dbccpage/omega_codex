import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Uniform.DensityDecay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfDensities

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings FormsAsCovers.Period FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place DegOne)
open Grand (thetaCode HasField Fld legField)

theorem exists_one_prime {L : Lin} [World L] [Grand.Arith L] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n] [Subsingleton (NumberField.InfinitePlace (Fld n))]
    {Λ : LanglandsGroupTheory.Labels N (Fld n)} (h : Fast.IsOrdinary Λ (Fast.ordinary L n)) (S : Finset (Place (Fld n))) : ∃ 𝔭 ∉ S,
    ∀ {L' : Lin} [World L'] [Sheaves L'] [Places L'] {Y} {M : Integers.Cover (thetaCode L) Y} {Γ : LanglandsGroupTheory.Labels M (Fld n)} {q : flow Λ →ₜ* flow Γ},
      Fast.IsRestriction q → legField L n ≤ M.field → ∀ R : Realisation M L', ∃ J, (boxes R Γ).prime J = 𝔭 := by
  let Good (𝔭 : Place (Fld n)) (w : flow Λ) := Fast.incl Λ w ∈ Fast.periods N (Fast.ordinary L n 𝔭)
  have many : ∀ᶠ 𝔭 in cofinite, (∃ u, Λ.IsFrob 𝔭 (flowEquiv Λ u) ∧ Good 𝔭 u) ∧
      ∀ U : Subgroup (flow Λ), (∀ w, (flow Λ).pos w = 0 → Good 𝔭 w → w ∈ U) → Hermite.Unramified 𝔭 U := by
    refine Maass.Legs.eventually_primesAbove.1 ?_
    filter_upwards [h.factors.exists_selects ((LanglandsGroupTheory.likely_hasLength N).and h.isTrue)] with p k 𝔭 m
    obtain ⟨v, k, s, l, t⟩ := k 𝔭 m _ ((withDensity_absolutelyContinuous _ _ (ae_iff.1 (Fast.ae_periods N (Fast.ordinary L n 𝔭)))).trans_le bot_le)
    obtain ⟨θ, a, pos⟩ := l.mem
    obtain ⟨u, e, fr⟩ := t 𝔭 s θ a pos
    replace a := e ▸ pow_mem a (primeDegree 𝔭)
    exact ⟨⟨u, fr, not_not.1 k s.pos a⟩, fun U k' => ⟨p, _, _, .place N v, m, l, ⟨u, a, fr⟩, fun w a z => k' w z (not_not.1 k s.pos a)⟩⟩
  replace many := many.and h.rational
  have : Infinite (Place (Fld n)) := ⟨fun _ => by
    obtain ⟨p, e, k⟩ := (h.factors.sum_logb.and (Maass.Legs.eventually_primesAbove.2 (show ∀ᶠ _ : Place (Fld n) in cofinite, False by simp))).exists
    exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 (e.symm.trans (Finset.sum_eq_zero fun _ m => (k _ m).elim)))⟩
  obtain ⟨𝔭, ⟨⟨⟨_, -, g⟩, -⟩, r⟩, out⟩ := (many.and S.eventually_cofinite_notMem).exists
  refine ⟨𝔭, out, fun {L'} _ _ _ {Y M Γ q} res le R => ?_⟩
  have per {𝔭 w θ} (r : Fast.IsRational Λ (Fast.ordinary L n 𝔭)) (g : Good 𝔭 w) : IsConj (q w) θ → (boxes R Γ).IsPeriod 𝔭 θ :=
    Eqns.isPeriod_of_mem R le h.factors (r.restrict res) fun U n => by
      obtain ⟨f, res, e⟩ := res
      exact (g _ (f.continuous.tendsto _ (e w ▸ n))).mono fun _ => .imp_right fun ⟨u, a, b⟩ => ⟨f u, res.periods a, b⟩
  obtain ⟨l, _, p, -⟩ := per r g (.refl _)
  exact p.exists

end FormsAsCovers.Cover

namespace FormsAsCovers.Summit.Main.Choices
open Grand.Limit Filter Fibres Strong

variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

abbrev allDensities (k : Option (Fin 2)) (y : ℝ) (H h) := ⋃ j, C.densities a k j y H h

theorem grows_all (k y H) : Grows (C.allDensities a k y H) := fun _ _ c => Set.iUnion_mono fun _ => grows_values H c

set_option maxHeartbeats 800000 in
theorem fades_allDensities (k : Option (Fin 2)) (y) {i} (e : k.getD i = i) {u : C.T.P → ℝ} (c : IsConvex u) : HasSmallNormOnCover C.top C.poles (u ∘ C.place i) (C.allDensities a k y) := by
  obtain ⟨⟨f⟩, _, _, suits⟩ := And.intro (C.lifting_place i).hom (C.isSolved a k).suits
  have true := FormsAsCovers.Cover.isTrue_base C.isTrue
  obtain ⟨𝔭, good, fibre⟩ := FormsAsCovers.Cover.exists_one_prime (n := Graph.base G.n) (Period.Fast.isOrdinary (n := Graph.base G.n) C.abs true) C.S
  have legs (j) : ∃ J : ((FilterPositions.towerLevels C (k.getD 0)).X j).legs, J.1.prime = 𝔭 := by
    obtain ⟨J, rfl⟩ := fibre (C.tower.towerLevels.C j).restricts (FormsAsCovers.Cover.group_eq_fixing (n := Graph.base G.n) C.abs true (C.tower.towerLevels.C j).restricts).1 (C.tower.towerLevels.C j).R
    obtain ⟨J, m, e, -⟩ := ((FilterPositions.towerLevels C (k.getD 0)).X j).enough J ∅ good (by simp)
    exact ⟨⟨J, m⟩, e⟩
  choose J prime using legs
  have rule := C.isRule a k
  have count (j : ℕ) := ((FilterPositions.towerLevels C (k.getD 0)).X j).countable.2
  rw [show (C.factorParameters a k).forms = (C.factorsOf a k).map (.map (C.pr ∘ ·) id) by cases k <;> rfl] at rule
  have mem : _ ∈ C.factorsOf a k := List.mem_map_of_mem (a := i) (by cases k; fin_cases i <;> simp; simpa using e.symm)
  rw [← C.poles_eq i]
  have self {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Z} (p : 0 ≤ Z) : X.Negligible Z Z := .of_le (c := 1) p (.of_convex (by simpa using! IsConvex.zero))
  exact hasSmallNormOnCover_all (J := J) (count := count) C.family (Nat.le_of_succ_le G.rank) suits.tame (fun j => ((FilterPositions.towerLevels C (k.getD 0)).X j).hasDegrees suits.family.dets) rule
    (fun j => FormsAsCovers.Cover.Eqns.isChebotarev_onto C.frob.isChebotarev (C.tower.towerLevels.C j).onto) (fun j => ((FilterPositions.towerLevels C (k.getD 0)).X j).good _ (J j).2) (C.areFactors a k)
    (fun j => ((C.areFactors a k j _ mem).2.1.special _).trans (congrArg _ (prime j))) mem
    ((Total.isSolid C.atlases.one (B := ⟨_, C.convex_poles⟩) c C.T.poles_nonneg (self C.T.poles_nonneg)).pull
      (C := ⟨_, f.isPull.convex C.convex_poles⟩) f C.T.poles_nonneg (fun _ => C.T.poles_nonneg _) (self fun _ => C.T.poles_nonneg _))

theorem exists_round_all (k : Option (Fin 2)) (y) : ∃ U, IsConvex U ∧ ∀ R ≥ (1 : ℝ), ∃ c ≥ 0, ∀ᶠ H in polars C.Top, ∀ V, (∀ π ∈ C.factorsOf a k, IsConvex (R • V - U ∘ π.1)) →
    Full C.top (C.allDensities a k y H) V ∅ c := by
  obtain ⟨_, _, suits⟩ := (C.isSolved a k).suits
  obtain ⟨U, cU, round⟩ := exists_round (N := C.N) C.top C.family (Nat.le_of_succ_le G.rank) suits.tame
  refine ⟨U, cU, fun R one => ?_⟩
  obtain ⟨c, c0, round⟩ := round (C.factorParameters a k).lines (C.factorsOf a k) y R one
  suffices ∀ j, ∀ᶠ H in polars C.Top, ∀ V, (∀ π ∈ C.factorsOf a k, IsConvex (R • V - U ∘ π.1)) → Full C.top (C.densities a k j y H) V ∅ c from
    ⟨c, c0, (eventually_countable_forall.2 this).mono fun H all V dom _ _ _ _ _ _ _ am has thick on τ m => (Set.mem_iUnion.1 m).elim (all · V dom am has thick on τ)⟩
  intro j
  have rule := C.isRule a k j
  have := ((FilterPositions.towerLevels C (k.getD 0)).X j).countable.2
  rw [show (C.factorParameters a k).forms = (C.factorsOf a k).map (.map (C.pr ∘ ·) id) by cases k <;> rfl] at rule
  obtain ⟨J⟩ := ((FilterPositions.towerLevels C (k.getD 0)).legs j).to_subtype
  exact round (J := J) (((FilterPositions.towerLevels C (k.getD 0)).X j).hasDegrees suits.family.dets) rule (((FilterPositions.towerLevels C (k.getD 0)).X j).good _ J.2) (C.areFactors a k j)

theorem eventually_full_all (k : Option (Fin 2)) (y) : ∀ᶠ H in polars C.Top, ∀ᶠ r : ℝ in atTop, ∃ c ≥ 0, Full C.top (C.allDensities a k y H) (r • H.1) ∅ c := by
  obtain ⟨U, cU, round⟩ := C.exists_round_all a k y
  obtain ⟨c, c0, round⟩ := round 1 le_rfl
  filter_upwards [round, eventually_all.2 fun i => polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place i).pulls cU))] with H full mem
  exact (eventually_all.2 fun i => (Transport.IsAmple.polar (A := C.top.self.all.rich H)).eventually ⟨_, mem i⟩).mono fun r dom => ⟨c, c0, full _ (List.forall_mem_map.2 fun i _ => by rw [one_smul]; exact (dom i).2)⟩

theorem eventually_vanishes_all (k : Option (Fin 2)) (y) {i} (e : k.getD i = i) {z : C.T.P → ℝ} (c : IsConvex z) (pos : 0 ≤ z) :
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = C.poles → HasNorm C.top (C.allDensities a k y H) 0 {z ∘ C.place i} b 0 :=
  (((C.fades_allDensities a k y e c).hasNorm C.hasTheta_top C.poles_nonneg ((C.lifting_place 0).pulls C.convex_poles)
    (Tests.Space.mem_div ((C.lifting_place i).pulls c)) (pos <| C.place i ·)).and (C.eventually_full_all a k y)).mono fun H h big => h.1 big (C.grows_all a k y H) h.2

set_option maxHeartbeats 1000000 in
theorem exists_strong_all (k : Option (Fin 2)) (y : ℝ) {K : ℝ} (one : 1 ≤ K) : ∃ c ≥ 0, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (K • Q i)) →
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = C.poles → HasNorm C.top (C.allDensities a k y H) (C.onSides Q k) ∅ b c := by
  obtain ⟨U, cU, round⟩ := C.exists_round_all a k y
  obtain ⟨M, le⟩ := Divisors.exists_le cU
  obtain ⟨M, M1, le⟩ : ∃ M ≥ (1 : ℝ), ∀ p, |U p| ≤ M * majorant p := ⟨max 1 M, le_max_left .., fun p => (le p).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (majorant_pos p).le)⟩
  obtain ⟨A, cA, A0, A1, dom⟩ : ∃ A : C.T.P → ℝ, IsConvex A ∧ 0 ≤ A ∧ A ≤ majorant ∧ IsConvex ((2 * M) • A - U) := by
    have M0 : 0 < M := by positivity
    have c := Divisors.smul_mem M0.le (Divisors.majorant_mem (P := C.T.P))
    exact ⟨(2 * M)⁻¹ • (U + M • majorant), Divisors.smul_mem (by positivity) (Divisors.add_mem cU c),
      fun p => mul_nonneg (by positivity) (show 0 ≤ U p + M * _ by linarith only [abs_le.1 (le p)]),
      fun p => (inv_mul_le_iff₀ (by positivity)).2 (show U p + M * _ ≤ _ by linarith only [abs_le.1 (le p)]), by rwa [smul_inv_smul₀ (by positivity), add_sub_cancel_left]⟩
  obtain ⟨⟨c, c0, round⟩, D, D0, hodge⟩ := And.intro (round (2 * M) (by linarith)) (exists_reaches C.top one)
  refine ⟨D * c, by positivity, fun Q exceeds => ?_⟩
  have reach (i) (e : k.getD i = i) : Reaches C.top C.poles (A ∘ C.place i) (K • Q i ∘ C.place i) (C.allDensities a k y) := by
    obtain ⟨⟨f⟩, _, W, V, late, within⟩ := And.intro (C.lifting_place i).hom (exceeds i e)
    rw [show C.fast + ∑ j, ![C.slow] j = C.T.poles by rw [Fin.sum_univ_one]; exact C.poles_add.symm] at late within
    rw [← C.poles_eq i]
    refine ⟨f.isPull.convex cA, (A0 <| C.place i ·), (W · ∘ C.place i), (((Model.AtMost.of_le C.T.poles_nonneg A1).late _).trans late).pull f, fun m =>
      ⟨f.isPull.convex (within m).convex.1, ((Model.AtMost.of_le C.T.poles_nonneg (le_sup_right.trans (within m).le)).trans (within m).poles).pull f,
        f.isPull.convex (within m).inside, ?_⟩⟩
    exact (C.poles_eq i).symm ▸ C.fades_allDensities a k y e (Divisors.sup_mem (within m).convex.1 IsConvex.zero)
  have both : Reaches C.top C.poles (C.onSides (fun _ => A) k) (K • C.onSides Q k) (C.allDensities a k y) := by
    cases k
    exacts [by rw [onSides, onSides, smul_add]; exact (reach 0 rfl).add (reach 1 rfl), reach _ rfl]
  filter_upwards [hodge both C.hasTheta_top C.poles_nonneg ((C.lifting_place 0).pulls C.convex_poles), round] with H hodge round big
  refine hodge big (C.grows_all a k y H) c c0 (round _ (List.forall_mem_map.2 ?_))
  have x (i) := (C.lifting_place i).pulls dom
  have z (i) := (C.lifting_place i).pulls (Divisors.smul_mem (c := 2 * M) (by positivity) cA)
  obtain _ | i := k
  · exact List.forall_mem_cons.2 ⟨((x 0).add (z 1)).congr fun _ => by dsimp [onSides]; ring,
      List.forall_mem_singleton.2 (((x 1).add (z 0)).congr fun _ => by dsimp [onSides]; ring)⟩
  exact List.forall_mem_singleton.2 (x i)

end FormsAsCovers.Summit.Main.Choices
