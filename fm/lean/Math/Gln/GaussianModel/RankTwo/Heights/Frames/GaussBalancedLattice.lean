import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesInBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Minimiser

namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {A c e θ μ τ : ℝ} {X : Sys (Fun E)}

theorem Likely.mean_le_add {f g : MainLog → ℝ} {mean} (h : 𝓛.Likely e fun u => f u ≤ g u) (k : ∀ u, f u ≤ g u + c) (m : IsUniform 𝓛.lo 𝓛.hi mean) (p : 0 ≤ c)
    (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) : mean f ≤ mean g + e * c :=
  (mean.le_add_prob {u | ¬f u ≤ g u} (by simp) fun u _ => k u).trans (by gcongr; exact h mean m)

variable (𝓛) in
theorem exists_deficit (x : 𝓛.HasSize 0 c X) (p : 0 < θ) (q : 0 < μ) :
    ∃ d : MainLog → ℝ, Continuous d ∧ (∀ u, d u ∈ Icc 0 1) ∧ ∀ {u Y η}, 𝓛.Reduces u X Y → (Y.BalancedAt 𝓛.γ θ η μ ↔ d u ≤ η) := by
  obtain ⟨N, A, -, -, -, -, -, rfl⟩ := x.exists_off countable_empty
  obtain ⟨n, a, r, -⟩ := Sizes.hasSize_sys.1 x
  choose B b _ using fun u => 𝓛.exists_values u a
  have := fun u => (b u).hasLim
  have s (u) := (b u).share_emb Huge.γ_mem N
  refine ⟨fun u => 1 - 𝓛.γ.hullAt θ μ (lat (𝓛.emb u N)) (B u) / (μ * exc (Fun.const E N) A), ?_, fun u => ⟨?_, ?_⟩, fun {u Y η} y => ?_⟩
  · refine continuous_const.sub (.div_const (continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun v => ?_)
      (mul_zero μ ▸ (Huge.tendsto_dist 𝓛.generic 𝓛.continuous_emb a (fun u => (b u).gauss) u).const_mul μ))) _)
    have k := 𝓛.γ.hullAt_le_add_dist θ μ (𝓛.emb 0 N) (B u) (B v)
    simp only [dist_comm (B u _)] at k
    simp only [𝓛.emb_neutral u n, 𝓛.emb_neutral v n, Real.dist_eq, abs_le]
    constructor <;> linarith [𝓛.γ.hullAt_le_add_dist θ μ (𝓛.emb 0 N) (B v) (B u)]
  · have := 𝓛.γ.deficitAt_nonneg θ μ (lat (𝓛.emb u N)) (B u)
    rw [𝓛.γ.deficitAt_eq θ μ (lat _), span_lat, s] at this
    exact sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  · exact sub_le_self _ (div_nonneg (Weight.hullAt_nonneg ..) (by positivity))
  · have c := y.close ((b u).reduces N) Huge.γ_mem
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    exact Iff.trans ⟨(c.balancedAt ·), (c.symm.balancedAt ·)⟩ (by simp [Samp.BalancedAt, s])

theorem HasFrames.exists_stable (F : 𝓛.HasFrames) (sees : 𝓛.SeesPoints) {v} (m : v ∈ 𝓛.means) (p : 0 < θ) (t : 0 < τ) (o : τ ≤ 1) (a : 0 < A) :
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, (𝓛.late y z z).NeBot → ∃ X C, Degrees S j (fun _ => (1 + τ) * A) X ∧ (∀ u, 𝓛.IsLattice u X (C u)) ∧ 𝓛.Stable y z v θ τ (A ^ 2) C := by
  obtain rfl | rfl := m
  · filter_upwards [F.exists_frame a (lt_min p t)] with z h y y0 _
    obtain ⟨X, d, h⟩ := h y y0
    choose C c using fun u => 𝓛.exists_reduces u d.over
    exact ⟨_, C, d.mono fun _ => by gcongr; simp, fun u => (c u).isLattice,
      Eventually.mono (h.mono (min_le_left ..) (min_le_right ..)) fun _ h => h.mono fun u h Y y => h _ (y.mul (c u))⟩
  obtain ⟨ξ, x, -, sees⟩ := sees.balancedAt.exists (η := τ ^ 2 / 4) (by positivity) (by nlinarith)
  obtain ⟨K, K1, big⟩ := exists_ge_ge 1 (3 * A / (ξ * θ))
  rw [div_le_iff₀ (by positivity)] at big
  obtain ⟨ε, ⟨ε0, ε₁⟩, -, ε₂⟩ := ((eventually_small (τ / 8)).and (eventually_small (τ ^ 2 / 200 / K))).exists
  rw [le_div_iff₀ (by positivity)] at ε₂
  obtain ⟨e, ⟨e0, e₁⟩, ⟨-, e₂⟩, -, e₃⟩ := ((eventually_small ε).and ((eventually_small θ).and (eventually_small (ε ^ 4 / 720)))).exists
  have θ₁ : θ ≤ K * θ := le_mul_of_one_le_left p.le K1
  have p' := p.trans_le θ₁
  have εK : ε ≤ ε * K := le_mul_of_one_le_right ε0.le K1
  filter_upwards [F.exists_frame a e0, F.exists_frame (div_pos a e0) e0, eventually_small (min e (e * A))] with z h h' ⟨z0, small⟩ y y0 _
  obtain ⟨⟨s, f, h⟩, s', f', h'⟩ := And.intro (h y y0) (h' y y0)
  obtain ⟨_, size⟩ : ∃ c, 𝓛.HasSize 0 c (prod S j s) := by
    classical exact ⟨_, (𝓛.exists_hasSize_prod (s.map (·.g)).toFinset).choose_spec.2 0 s fun m x => by simpa using ⟨m, x, rfl⟩⟩
  generalize prod S j s = X at f h size; generalize prod S j s' = X' at f' h'
  have z₁ := (le_min_iff.1 small).2
  choose! d cont mem iff using fun (O : Sys (Fun E) × ℝ) (l : 0 < O.2 ∧ ∀ i, 𝓛.HasSize i z O.1) =>
    𝓛.exists_deficit ((l.2 0).mul size) p' (mul_pos (pow_pos a 2) l.1)
  let I O := (∫ u in legBox 𝓛.lo 𝓛.hi, d O u) / 𝓛.vol
  have eq {O mean} (l) (m : IsUniform 𝓛.lo 𝓛.hi mean) : mean (d O) = I O := m.eq (cont O l) (.of_mem (mem O l))
  have bdd : ∀ᶠ O in 𝓛.late y z z, I O ∈ Icc 0 (τ ^ 2 / 4 + 2 * e) := by
    filter_upwards [h, 𝓛.eventually_isUpperBaseAt_legs ∅, 𝓛.eventually_hasSize] with O h k l
    have l := And.intro k.pos l
    obtain ⟨mean, m⟩ := exists_isUniform 𝓛.lt
    have := m.isMean; have := Bdd.of_mem (mem O l); have := k.pos
    rw [← eq l m]
    refine ⟨mean.nonneg fun u => (mem O l u).1, (Likely.mean_le_add (g := fun _ => e + τ ^ 2 / 4) (h.mem.mono fun u ⟨i, h⟩ => ?_)
      (fun u => (mem O l u).2.trans (le_add_of_nonneg_left (by positivity))) m zero_le_one).trans (by simp; linarith)⟩
    obtain ⟨Y, y⟩ := 𝓛.exists_reduces u (k.over.mul f.over)
    exact (iff O l y).1 (sees i (k.degrees.mul f) y.isLattice ((h Y y).mono (e₂.trans θ₁) le_rfl) (by nlinarith) p' (by positivity) _ Huge.γ_mem)
  obtain ⟨O, ⟨h₁, h₂, l₀, l⟩, top⟩ : ∃ O, (_ ∧ _ ∧ _ ∧ IsUpperBaseAt S j {X * X'} z O.1 O.2) ∧ ∀ᶠ T in 𝓛.late y z z, I T < I O + ε :=
    ((h.and (h'.and (𝓛.eventually_hasSize.and (𝓛.eventually_isUpperBaseAt_legs _)))).and_frequently ((frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _ (bdd.mono fun _ h => h.1))
      (sub_lt_self (limsup I (𝓛.late y z z)) ε0)).mono fun _ k =>
        eventually_lt_of_limsup_lt (sub_lt_iff_lt_add.1 k) (isBoundedUnder_of_eventually_le (bdd.mono fun _ h => h.2)))).exists
  have l₀ := And.intro l.pos l₀
  have := l.pos
  choose N n _ red using fun u => 𝓛.exists_holds u (l.over.mul f.over) countable_empty
  have min (u) := 𝓛.γ.isLenMinimiser (A ^ 2 * O.2) (N u).lat ((N u).vanish fun _ => K * θ)
  choose C U iso cU bal using fun u => (n u).valid.exists_iso (min u).le (min u).within
  refine ⟨_, C, (l.degrees.mul f).mono fun _ => by nlinarith, fun u => (n u).lattice.iso (iso u), ?_⟩
  filter_upwards [h, h', top, bdd, 𝓛.eventually_isUpperBaseAt_legs {1 * (O.1 * X)}, 𝓛.eventually_hasSize] with T h₃ h₄ top bdd l' l₁
  have l₁ := And.intro l'.pos l₁
  have := l'.pos
  let η u := (K + 1) * (d T u + 10 * ε) - K * d O u
  have good : 𝓛.Likely (4 * e) fun u => 0 ≤ η u ∧ ∀ Y, 𝓛.Reduces u T.1 Y → (Y * C u).BalancedAt 𝓛.γ θ (η u) (A ^ 2 * T.2) := by
    refine ((h₁.and (h₂.and (h₃.and h₄))).of_le (by linarith)).mono fun u ⟨h₁, h₂, h₃, h₄⟩ => ?_
    have r {X} := 𝓛.exists_reduces (X := X) u
    obtain ⟨M, m⟩ := r l.over; obtain ⟨Y, y⟩ := r f.over; obtain ⟨Y', y'⟩ := r f'.over
    obtain ⟨B, b, off, c⟩ := 𝓛.exists_holds u l'.over ((n u).valid.countable.union (cU u))
    have dis := (disjoint_union_left.1 off).1
    have le : e ≤ K * θ + θ := by linarith
    have P := l.precedes (ξ := ε ^ 2) l' (by simp) (by simp) f f' (Degrees.one.mono fun _ => by simp; positivity) Huge.w_mem m.isLattice
      ((mul_one T.1).symm ▸ b.lattice) y.isLattice y'.isLattice ((h₁ _ (m.mul y)).mono le le_rfl) ((h₂ _ (m.mul y')).mono le le_rfl)
      ((h₃ _ (c.mul y)).mono le le_rfl) ((h₄ _ (c.mul y')).mono le le_rfl) (by rwa [max_self]) (by field_simp; rfl) (by linarith) (by nlinarith)
    rw [mul_one] at P
    obtain ⟨R, r, s⟩ := (P.close ((m.mul y).close (red u)) (c.close c)).spans Huge.w_mem (n u) b dis (by linarith)
    have unit : T.2 / O.2 * (A ^ 2 * O.2) = A ^ 2 * T.2 := by field_simp
    have V := (n u).valid
    have := V.rank_pos
    have k := s.balanced (d := d O u) (d' := d T u) (η := η u) (r _ Huge.γ_mem) V b.valid dis (min u).le (min u).twist_le
      (𝓛.γ.lies_lenMinimiser _ V.countable V.lies fun z => Lies.vanish V.lies (V.kernel_on z)) ?_ ?_ ?_
    · rw [unit] at k
      refine ⟨?_, fun Z z => ((c.close z).mul _).balancedAt (mul_comm (C u) _ ▸ bal u B b.valid off _ _ _ _ k)⟩
      have := (Weight.deficitAt_nonneg ..).trans ((Weight.balanced_iff p (.of_le ((Space.mul_le_lat V b.valid dis (min u).le le_rfl
        (𝓛.γ.lies_lenMinimiser _ V.countable V.lies fun z => Lies.vanish V.lies (V.kernel_on z)) b.valid.lies).trans inf_le_right))).1 k)
      rw [span_mul, (min u).span_eq, span_lat, span_lat, ← Space.mul_source, (V.mul b.valid dis).mean_share] at this
      exact nonneg_of_mul_nonneg_left this (mul_pos (by positivity) (V.mul b.valid dis).rank_pos)
    · have k := (iff O l₀ (red u)).1 ((V.balancedAt_iff p').2 (le_of_eq (show _ = K * θ * (𝓛.γ.lengthDeficit (A ^ 2 * O.2) (N u).lat ((N u).vanish fun _ => K * θ) /
        (K * θ * (A ^ 2 * O.2) * (N u).rank)) * _ * _ by field_simp)))
      rw [le_div_iff₀ (by positivity), (min u).lengthDeficit_eq, V.lenShare_quot _ (min u).le fun _ => K * θ, V.share_self _ fun _ => p'.le,
        show (𝓛.γ fun _ => K * θ) = K * θ by simp] at k
      linarith
    · rw [unit, Space.toSample_mul V b.valid dis]
      refine (((m.mul y).close (red u)).mul _).balancedAt ?_
      convert m.isLattice.balancedAt ((iff T l₁ (c.mul y)).2 le_rfl) using 1; ac_rfl
    · linarith [mul_le_mul_of_nonneg_left (show ε ^ 2 ≤ ε by nlinarith) (add_pos p' p).le]
  have := Bdd.of_mem (mem O l₀); have := Bdd.of_mem (mem T l₁)
  have : Bdd η := by fun_prop
  refine ((good.and (Likely.of_mean (f := fun u => max (η u) 0) (η := τ / 2) (by simp) t fun mean m => ?_)).of_le (by linarith)).mono
    fun u ⟨h, k⟩ Y y => (h.2 Y y).mono le_rfl (max_le_iff.1 k).1
  have := m.isMean
  refine (Likely.mean_le_add (g := η) (c := K) (good.mono fun _ h => max_le le_rfl h.1) (fun u => max_le (by linarith) ?_) m (by linarith)).trans ?_
  · simp only [η]; nlinarith [(mem O l₀ u).2, (mem T l₁ u).1]
  · simp [η, eq l₀ m, eq l₁ m]; nlinarith [bdd.2]

end RankTwoForms.Heights.Legs
