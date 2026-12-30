import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.PeriodicDensity
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.GenericAddress

namespace SteinbergRankThree.Coordinates.Pattern
open Filter Topology GaussianFoundations Maass RankTwoForms Half Separation Separation.SeparatingCoordinate

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {p : Pattern K} {l : Filter Lam.Point}

theorem steady_spread (p : Pattern K) : Steady p.spread := fun ε e => by
  have k : ∀ᶠ t in 𝓝 (0 : Addr), ∀ u x, dist ((p.pull 1 (u + t)).atPoint x) ((p.pull 1 u).atPoint x) ≤ ε / 2 := by
    filter_upwards [(Continuous.tendsto' (f := fun t : Addr => ((1, t, 0) : Addrˣ × Addr × ℝ × ℝ)) (by fun_prop) 0 (1, 0) rfl).eventually
      (p.eventually_dist_value (half_pos e))] with t h u x
    obtain ⟨g, z, rfl⟩ := Lam.exists_place x
    simpa [coord_eq_pull, pull_pull] using h g u 0 0 z 0
  exact (k.prod_nhds k).mono fun t h x u => (dist_dist_dist_le ..).trans ((add_le_add (h.1 _ x) (h.2 _ x)).trans_eq (add_halves ε))

theorem spread_mem (p : Pattern K) (x u) : p.spread x u ∈ Set.Icc 0 1 := by
  have k (X Y : K.Sub Unit) : dist X Y ≤ 1 := by grw [dist_eq_rk, ← rk_nonneg (X ⊓ Y), le_top (a := X ⊔ Y)]; simp
  exact ⟨dist_nonneg, k ..⟩

theorem Basic.exists_ruler (b : p.Basic) (per : p.IsPeriodic) (s : p.DistancesTendToGeneric l) : ∃ (n : ℕ) (d : Fin (n + 1) → Dˣ),
    (∀ i, ∀ v ∈ Addr.lattice 1, p.pull 1 (addr (d i) * v) = p) ∧ ∃ δ > 0, ∀ᶠ R in atTop, ∀ u, ∀ v ∈ shell, ∀ᶠ x in l,
      δ ≤ mean R fun t => ∑ i, p.spread x (addr (d i) * (u + t), addr (d i) * (u + re v + t)) := by
  obtain ⟨meets, t⟩ := s
  choose f t using t
  have place := (tendsto_comap (f := Lam.place 1) (x := l)).mono_left (inf_le_right (a := generic Hs))
  have := place.neBot
  have gen (u) : Tendsto (fun z => dist ((p.pull 1 u.1).value z 0) ((p.pull 1 u.2).value z 0)) (generic Hs) (𝓝 (f u)) := by
    obtain ⟨r, k⟩ : ∃ r, Tendsto (fun z => dist ((p.pull 1 u.1).coord 1 z) ((p.pull 1 u.2).coord 1 z)) (generic Hs) (𝓝 r) :=
      (em _).elim (⟨0, ·⟩) fun n => (Separate.exists_pos (isSlow_coord _ 1) (isSlow_coord _ 1) n).imp fun _ => And.right
    obtain rfl : r = f u := tendsto_nhds_unique (k.mono_left inf_le_left) (((t u).comp place).congr fun z => by simp [spread])
    simpa using k
  have ⟨N, z, fix⟩ := per
  have k (v) (m : v ∈ shell) : ∃ d : Dˣ, addr d ∈ Addr.multiples N ∧ ∃ O ∈ 𝓝 v, ∃ δ > 0, ∀ᶠ R in atTop, ∀ u, ∀ v' ∈ O,
      δ ≤ mean R fun t => f (addr d * (u + t), addr d * (u + re v' + t)) := by
    obtain ⟨d, i, n⟩ := exists_not_period b z (ne_of_mem_of_not_mem m zero_notMem_shell)
    exact ⟨d, i, (Sees.dilate (g := unitAddr d) (sees gen per n)).exists_le_mean
      ((p.steady_spread.limit t).comp (.prodMap (.mulLeft (addr d)) (.mulLeft (addr d))) ((continuous_const_mul _).prodMap (continuous_const_mul _)))
      fun _ => isClosed_Icc.mem_of_tendsto (t _) (.of_forall fun _ => p.spread_mem ..)⟩
  choose! d mem O o δ pos big using k
  obtain ⟨F, sub, cover⟩ := isCompact_shell.elim_nhds_subcover O o
  obtain ⟨n, c⟩ : ∃ n, F.card = n + 1 := Nat.exists_eq_add_one.2 <| Finset.card_pos.2 <|
    let ⟨_, m⟩ := shell_nonempty; let ⟨v, i, _⟩ := Set.mem_iUnion₂.1 (cover m); ⟨v, i⟩
  let e := (F.equivFinOfCardEq c).symm
  obtain ⟨ε, p0, lt⟩ := (F.eventually_all.2 fun v m => eventually_lt_nhds (pos v (sub v m))).exists_gt
  refine ⟨n, fun i => d (e i), fun i v m => fix _ ⟨mul_mem_finite _ m.1, ?_⟩, ε, p0, ?_⟩
  · simpa using Addr.mul_mem_multiples (mem _ (sub _ (e i).2)) m.2
  filter_upwards [F.eventually_all.2 fun v m => big v (sub v m)] with R big u v m
  obtain ⟨w, i, m⟩ := Set.mem_iUnion₂.1 (cover m)
  filter_upwards [p.steady_spread.eventually_le_mean t (by fun_prop) ((lt w i).trans_le (big w i u v m))] with x h
  have := p.steady_spread.continuous x
  exact h.trans (mean_mono fun _ _ => le_trans (by simp) (Finset.single_le_sum (fun _ _ => (p.spread_mem ..).1) (Finset.mem_univ (e.symm ⟨w, i⟩))))

end SteinbergRankThree.Coordinates.Pattern
