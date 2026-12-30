import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LargerBadSet
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ExhaustedBases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ClassField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.UniformRadius
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData02
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.BaseCoordinates

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology NumberField
open GaussianFoundations.Ideles (Place)
open FormsAsCovers.Infinity.True (AreBandCutoffProfiles)
open FormsAsCovers.Summit.Near (IsBell)

variable (G : Given)

theorem grids : ∀ᶠ C in choices G, C.HasGrids := eventually_choices.2 fun X => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ =>
  .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => (X.T.eventually_isGrid.filter_mono Counted.aligned_le).mono fun _ h =>
    .of_forall fun _ above _ => ⟨h.1.1, (h.2 above).1⟩

theorem Given.two_le : 2 ≤ frank G.n := Nat.le_of_succ_le G.rank

variable {G} {Q : ∀ U : Universe G, LieCover.BandEquationCondition U.L G.n} {Q' : ∀ U : Universe G, LieCover.SubcoverPredicate U.L G.n}

structure Tower.Obeys {X : Scene G} {S} (tower : Tower X S) (Q : LieCover.BandEquationCondition X.L G.n) : Prop where
  storey (j : ℕ) : (tower.towerLevels.C j).Obeys X.T (tower.towerLevels.X j).order Q
  finer (C : LieCover X.Λ) (j : ℕ) : ∃ (D : LieCover X.Λ) (F : _) (T : Total X.𝓖 X.𝓗 F) (f : X.T.Hom T) (A : D.TotalSpaceBandData X.Fr S T),
    D.Obeys T A.bands.order Q ∧ C ≤ D ∧ tower.towerLevels.C j ≤ D ∧ D.IsStraight ∧
    T.bases = G.bases ∧ T.IsTarget ∧ ∀ i, tower.towerLevels.C i ≤ D → ∀ p : T.Seen, LieCover.Agree (tower.towerLevels.C i) D ((tower.towerLevels.X i).order (f.below p)) (A.bands.order p.1)
  serves (j : ℕ) : (tower.towerLevels.C j).Serves X.Fr ∅ X.T Q
  above (C : LieCover X.Λ) (j : ℕ) : ∃ (D : LieCover X.Λ) (F : _) (T : Total X.𝓖 X.𝓗 F) (_ : X.T.Hom T), D.Serves X.Fr ∅ T Q ∧ C ≤ D ∧ tower.towerLevels.C j ≤ D ∧ T.IsTarget
  exhausts : LieCover.Exhausts tower.towerLevels.C X.surface.F

structure Tower.Rises {X : Scene G} {S} (tower : Tower X S) (Q : LieCover.SubcoverPredicate X.L G.n) : Prop where
  own : LieCover.Rises X.Fr tower.towerLevels.C X.T Q
  low : LieCover.HoldsOnExistingBands tower.towerLevels.C X.surface Q fun j => X.T.AreLow (tower.towerLevels.X j)
  finer (C : LieCover X.Λ) : ∃ (F : _) (T : Total X.𝓖 X.𝓗 F) (_ : X.T.Hom T) (D : ℕ → LieCover X.Λ), LieCover.Rises X.Fr D T Q ∧ C.cover.field ≤ F.F.field ∧ T.IsTarget

theorem exists_scene (U : Universe G) (usual : (Q U).IsUsual) (usual' : (Q' U).IsUsual U.Λ) :
    ∃ X : Scene G, X.toUniverse = U ∧ ∀ S, ∃ A : Tower X S, A.Obeys (Q X.toUniverse) ∧ A.Rises (Q' X.toUniverse) := by
  obtain ⟨⟨hodge, uses, exists_hodge_enlargement⟩, 𝓗, legs⟩ := And.intro (exists_landsImpliesReady U.L G.two_le Classical.ofNonempty) (Powers.Points.exists_seesLegs_one U.L G.n)
  obtain ⟨_, full⟩ := Total.Ground.exists_isFull U.L G.n
  obtain ⟨⟨A, finite, real, nested, solutions, receives⟩, D, straight, cofinal⟩ := And.intro (Fibres.exists_class_covers U.abs U.frob U.recurrence) (LieCover.exists_cofinal U.Λ)
  obtain ⟨i, large⟩ := eventually_atTop.1 (cofinal (LieCover.exists_exhausting U.Λ).choose)
  obtain ⟨F, T, B, -, bases, ⟨target, regular, own, low⟩, obeys, under, agree, finer⟩ := LieCover.exists_rising (𝓗 := 𝓗) U.abs U.isTrue U.frob G.two_le G.bases uses hodge.suits.sees legs full
    (fun _ => ∅) finite real (straight <| · + i) nested (large _ <| Nat.le_add_left i ·) usual usual'
  replace cofinal (C j) := ((tendsto_add_atTop_nat i).eventually ((cofinal C).and (cofinal (A j)))).exists
  refine ⟨⟨U, hodge, exists_hodge_enlargement, 𝓗, F, T, target, bases, regular, receives _ own.1.le⟩, rfl, fun S => ⟨⟨LieCover.towerLevels (T := T) (C := A) U.abs U.isTrue
    (fun j => ⟨_, (B j).R, (B j).rich, (B j).bands.outside S.empty_subset⟩) real nested agree, under, nested, agree, solutions, fun C j => ?_⟩,
    ⟨(obeys · |>.1), fun C j => ?_, (obeys · |>.2), fun C j => ?_, own.1.1, own.1.2, own.1.3⟩, ⟨⟨own.1.1, own.1.2, own.1.3⟩, own.2⟩,
    ⟨⟨own.1.1, own.1.2, own.1.3⟩, low.2.imp fun _ => .imp_right fun k j => ⟨(k j).1, fun J => (k j).2 ⟨J.1, J.2.1⟩, (k j).3⟩⟩, fun C => (fun j : ℕ => ?_) 0⟩⟩
  all_goals obtain ⟨k, a, b⟩ := cofinal C j; obtain ⟨F, T, f, B, h, rest⟩ := finer k
  exacts [⟨_, F, T, f, ⟨_, B.R, B.rich, B.bands.outside S.empty_subset⟩, a, b, straight _, rest⟩, ⟨_, F, T, f, ⟨_, B.R, B.rich, B.bands.outside S.empty_subset⟩, h.1, a, b, straight _, rest⟩,
    ⟨_, F, T, f, h.2.1, a, b, rest.2.1⟩, ⟨F, T, f, _, h.2.2.choose_spec, (LieCover.le_iff_field.1 a).trans h.1.1, rest.2.1⟩]

theorem bump_isBell (f : ContDiffBump (0 : ℝ)) {c : ℝ} (one : 1 ≤ c) : IsBell f.rOut (f · / c) := have pos := one_pos.trans_le one
  ⟨f.contDiff.div_const c, fun _ => div_nonneg f.nonneg pos.le, fun _ => (div_le_one pos).2 (f.le_one.trans one),
    div_pos (f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)) pos, fun ne => not_lt.1 fun l => ne (by simp [f.zero_of_le_dist (by simpa using l.le)])⟩

theorem exists_divisor_small {η : ℝ} (pos : 0 < η) : ∃ ψ ρ : ℝ → ℝ, HasCompactSupport ψ ∧ IsBell (2 * η) ρ ∧ ∀ c ≥ 1, IsBell η (ψ · / c) ∧ AreBandCutoffProfiles η (ψ · / c) ρ := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos pos, half_lt_self pos⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, pos, lt_two_mul_self pos⟩
  have k : IsBell (2 * η) ρ := by simpa using bump_isBell ρ le_rfl
  exact ⟨ψ, ρ, ψ.hasCompactSupport, k, fun c l => have h := bump_isBell ψ l
    ⟨h, h.smooth, h.le, fun _ => h.near, k.smooth, fun t l => ρ.one_of_mem_closedBall (by simpa), fun _ => k.near⟩⟩

theorem eventually_coprime {F : Type} [Field F] [NumberField F] {d : ℕ} (ne : d ≠ 0) : ∀ᶠ S : Finset (Place F) in atTop, ∀ 𝔭 ∉ S, ↑d ∉ 𝔭.asIdeal :=
  (eventually_ge_atTop (Ideal.finite_factors (I := .span {(d : 𝓞 F)}) (by simpa)).toFinset).mono fun _ l _ =>
    mt fun m => l ((Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 m))

theorem eventually_classes (X : Scene G) : ∀ᶠ k in atTop, ∀ᶠ o in atTop, ∀ᶠ N : ℕ+ in ⨅ M : ℕ+, 𝓟 {N | M ∣ N}, ∀ᶠ ε in 𝓝[>] 0,
    ∃ A : Exact.TubeFamily N (X.T.moved k) ε, ∀ᶠ S in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ κ, Nonempty (Classes X A o η κ S) := by
  have fam : Infinity.True.IsFamily X.pr := ⟨X.T.places.chains, X.T.places.dets, X.T.good⟩
  filter_upwards [X.T.eventually_moved] with k family
  filter_upwards [Fibres.eventually_exists_nestedBandPair X.T G.bases.hi G.bases.two fam] with o rims
  obtain ⟨⟨M, ne, suites⟩, μ, smooth, allowed⟩ := And.intro (X.T.hasCalmSuites (X.bases ▸ G.suits) family o) G.allowed
  refine mem_iInf_of_mem (⟨M, Nat.pos_of_ne_zero ne⟩ * G.level) (mem_principal.2 fun N dvd => ?_)
  replace dvd : M * G.level ∣ N := PNat.dvd_iff.1 dvd
  replace smooth := smooth.mono (dvd_of_mul_left_dvd dvd)
  have tame := smooth.tame (G.coords ⟨Classical.arbitrary _, G.suits.same.complex.1 _⟩)
  refine ((suites N (dvd_of_mul_right_dvd dvd) (μ := fun _ => μ) (φ := fun a => cond a G.φ (Complex.I • G.φ))
    (Bool.rec ⟨smooth.smul _, allowed.smul _⟩ ⟨smooth, allowed⟩)).and (Fibres.eventually_band_classes_uniform_radius G.form fam G.rank family tame)).mono fun ε ⟨⟨A, suites⟩, kit⟩ => ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop G.bad, eventually_coprime A.ne, X.solves N tame] with S bad good solves
  replace good (𝔭) (m : 𝔭 ∉ S) := And.intro (solves.1 𝔭 m) (good 𝔭 m)
  filter_upwards [suites, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 30 by simp)] with η suites small κ
  obtain ⟨ψ, ρ, compact, cutoff, bell⟩ := exists_divisor_small small.1
  have one : IsBell η ψ ∧ AreBandCutoffProfiles η ψ ρ := by simpa using bell 1 le_rfl
  obtain ⟨⟨V, outer, far⟩, V', inner, near⟩ := And.intro (suites one.2) (suites (bell 2 one_le_two).2)
  obtain ⟨⟨far, graphs⟩, near, -⟩ := And.intro (far κ) (near κ)
  obtain ⟨R, profile, width, areFar, rim⟩ := rims (l := fun s => Real.exp (s / 2)) (c := 1) family outer inner one.1.smooth.continuous compact (bell 2 one_le_two).1
    (by linarith [small.2]) (fun _ => by linarith) good (fun _ => (Real.exp_pos _).le) (by simp)
  obtain ⟨K, rfl, cut, band, mix⟩ := kit (a := true) (b := false) (η := η) (ρ := ρ) far R outer rfl rfl
    (by simpa only [profile, div_div] using (bell (2 * 8) (by norm_num)).2) small.2 solves.1 fun s => (rim s).1.trans_le fun p => by
      have := mul_nonneg (Real.exp_pos (s / 2)).le (X.pr p).chain.z_nonneg
      simp only [Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      clear * - this; grind
  exact ⟨{ family, level := dvd_of_mul_left_dvd dvd, bad, good, solves, small, ψ, ρ, bell := one.1, cutoff, profiles := one.2, V, V', outer, inner, far, near,
           graphs a := (graphs a).2, calm a := (graphs a).1,
           kit := K, class_params_eq := ⟨profile, width, cut, band⟩, rim, areFar, mix }⟩

instance instNeBotPNatIInfFilterPrincipalOfPredDvd : (⨅ M : ℕ+, 𝓟 {N : ℕ+ | M ∣ N}).NeBot := iInf_neBot_of_directed' (fun a b => ⟨a * b, principal_mono.2 fun _ => dvd_of_mul_right_dvd,
  principal_mono.2 fun _ => dvd_of_mul_left_dvd⟩) fun M => principal_neBot_iff.2 ⟨M, dvd_rfl⟩

theorem exists_choices_le (U : Universe G) (usual : (Q U).IsUsual) (usual' : (Q' U).IsUsual U.Λ) {p : Choices G → Prop}
    (h : ∀ᶠ C in choices G, C.tower.Obeys (Q C.toUniverse) → C.tower.Rises (Q' C.toUniverse) → p C) :
    ∃ S, ∀ δ > 0, ∃ C : Choices G, C.toUniverse = U ∧ C.S = S ∧ C.η ≤ δ ∧ p C := by
  have : Nonempty Exact.TheoryConstantsCost := ⟨Exact.modelConstantsCost 1⟩
  obtain ⟨X, same, tower⟩ := exists_scene U usual usual'
  obtain ⟨k, e, h⟩ := ((eventually_classes X).and (eventually_choices.1 h X)).exists
  obtain ⟨o, e, h⟩ := (e.and h).exists
  obtain ⟨N, e, h⟩ := (e.and h).exists
  obtain ⟨ε, ⟨A, e⟩, h⟩ := (e.and h).exists
  obtain ⟨S, e, h⟩ := (e.and (h A)).exists
  refine ⟨S, fun δ pos => ?_⟩
  obtain ⟨η, e, h, -, small⟩ := (e.and (h.and (Ioc_mem_nhdsGT pos))).exists
  obtain ⟨κ, h⟩ := h.exists
  obtain ⟨one, h, a⟩ := ((h (e κ).some (tower S).choose).and (Counted.aligned_le (Transport.eventually_isSpare X.T.counted))).exists
  obtain ⟨two, h, above, b⟩ := (h.and ((X.target.square.eventually_above one).and (Counted.aligned_le (Transport.eventually_isSpare X.target.square.counted)))).exists
  exact ⟨_, by exact same, by exact rfl, by exact small, h above ⟨a, b⟩ (tower S).choose_spec.1 (tower S).choose_spec.2⟩

theorem exists_obeying (U : Universe G) (usual : (Q U).IsUsual) {p : Choices G → Prop} (h : ∀ᶠ C in choices G, C.tower.Obeys (Q C.toUniverse) → p C) :
    ∃ S, ∀ δ > 0, ∃ C : Choices G, C.toUniverse = U ∧ C.S = S ∧ C.η ≤ δ ∧ p C :=
  exists_choices_le (Q' := fun _ _ _ _ _ _ => True) U usual (by simp [LieCover.SubcoverPredicate.IsUsual]) (h.mono fun _ k a _ => k a)

theorem exists_choices (U : Universe G) {p : Choices G → Prop} (h : ∀ᶠ C in choices G, p C) : ∃ S, ∀ δ > 0, ∃ C : Choices G, C.toUniverse = U ∧ C.S = S ∧ C.η ≤ δ ∧ p C :=
  exists_obeying (Q := fun _ _ _ _ _ => True) U (by simp [LieCover.BandEquationCondition.IsUsual]) (h.mono fun _ k _ => k)

end FormsAsCovers.Summit.Main
