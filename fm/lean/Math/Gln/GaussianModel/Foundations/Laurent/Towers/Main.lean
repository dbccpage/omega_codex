import Gln.GaussianModel.Foundations.Laurent.Towers.AttainedFunctions
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology Metric Ser

namespace AnalyticTower
variable {F : Type} [OpField F] {G : Type} [Group G] [MetricSpace G] [MeasurableSpace G] [CGroup G] {𝒟 : Disc F G} [𝒟.HasEquivalentFibres] {j : Irrep G → ℂ} {T : Tower j}
  {d : ℕ} {δ ε η K : ℝ} {u : (ℕ → ℝ × G) → ℝ}

theorem Attains.cauchy (h : Attains 𝒟 T (d + 1) δ u) (pos : 0 < d) (o : 0 < δ) : ∃ a Z e, Centred 𝒟 d (origin C T δ) δ a Z ∧
    ∀ n : ℕ, ∃ (I : Finset ℤ) (X : ℤ → Points F → Ser (Ser F)), (∀ m, Poly d (X m)) ∧ ∑ m ∈ I, X m (origin C T δ) = Z ∧
      ∀ m ∈ I, ∀ {s p y r}, Over T δ s p → y ∈ Icc (T.lo d : ℝ) (T.hi d) → (∀ g, r ≤ u (update s d (y, g))) →
        near 𝒟 d p a (fun i => (s i).2) δ * X m p ∈ Val (n * r / δ + m * (depth δ (T.mid d) - depth δ y) - e) := by
  obtain ⟨a, Z, e, z, H⟩ := h
  refine ⟨a, Z, e + 2 * depth δ (T.hi (d + 1)) * 𝒟.D, ⟨z.frames, z.ne, fun i _ => z.eq i (by omega)⟩, fun n => ?_⟩
  obtain ⟨X, poly, eq, big⟩ := H n
  obtain ⟨I, Y, poly, sum⟩ := poly.expand
  refine ⟨I, _, fun m => (poly m).smul ((origin C T δ d).val ^ m), (sum _).symm.trans eq, fun m i s p y r w k l => ?_⟩
  have := val_of_values (r := n * r / δ - e - (0 + 2 * depth δ (T.hi (d + 1)) * 𝒟.D))
    (Y := fun m => (t (Ser F) ^ depth δ y) ^ m • (near 𝒟 d p a (fun i => (s i).2) δ * Y m p)) (fun c z => ?_) m i
  · rw [smul_mem_val_iff (by simp [zpow_ne_zero])] at this
    rw [mul_smul_comm]; exact Val.mono (Val.smul this) (le_of_eq (by simp [origin]; ring))
  let q := update p d ⟨c, depth δ y, z, depth_pos⟩
  have above (g) : Over T δ (update s d (y, g)) q := ⟨o, update_mem w.mem pos k g, fun i => by by_cases e : i = d <;> simp [q, e, w.eq]⟩
  have same (i) (l : i < d) : q i = p i := update_of_ne l.ne ..
  convert val_of_succ (𝒟 := 𝒟) (a := a) (g := fun i => (s i).2) (X := X q) o ((above 1).le _) fun g => ?_ using 1
  · rw [show near 𝒟 d q a _ δ = near 𝒟 d p a (fun i => (s i).2) δ from all_congr fun i l => by simp only [sheet, same i l, same 0 pos]]
    simp only [sum, (poly _).congr same, Finset.mul_sum]; simp [q, Point.val, mul_zpow, mul_smul]
  · rw [show update (fun i => (s i).2) d g = _ from (comp_update Prod.snd s d (y, g)).symm]
    exact Val.mono (big (above g)) (by dsimp only; gcongr; exact l g)

theorem Attained.exists_le (h : Attained 𝒟 T 2 u) (c : ContinuousOn u (states T)) (pos : 0 < η) (small : η < 1 / 4) :
    ∃ s ∈ states T, ((s 1).1 = 1 - η ∨ (s 1).1 = 1 + η) ∧ u s ≤ 0 := by
  by_contra! H
  obtain ⟨ε, p, le⟩ := (isCompact_states.inter_right (t := {s : ℕ → ℝ × G | (s 1).1 = 1 - η} ∪ {s | (s 1).1 = 1 + η})
    (by apply IsClosed.union <;> apply isClosed_eq <;> fun_prop)).exists_forall_le' (c.mono inter_subset_left) fun s m => H s m.1 m.2
  obtain ⟨δ, a, (o : 0 < δ)⟩ := ((h _ (half_pos p)).and eventually_mem_nhdsWithin).exists
  obtain ⟨a, Z, e, z, k⟩ := a.cauchy one_pos o
  refine z.ne (eq_zero_of_val fun N => ?_)
  obtain ⟨n, big⟩ := Archimedean.arch (N + e) (div_pos (half_pos p) o)
  obtain ⟨I, X, -, rfl, v⟩ := k n
  refine sum_mem fun m i => ?_
  obtain ⟨y, e, l⟩ : ∃ y, (y = 1 - η ∨ y = 1 + η) ∧ 0 ≤ (m : ℝ) * (depth δ 1 - depth δ y) := (le_total 0 (m : ℝ)).elim
    (fun l => ⟨_, .inl rfl, mul_nonneg l (sub_nonneg.2 (depth_mono o (by linarith)))⟩)
    fun l => ⟨_, .inr rfl, mul_nonneg_of_nonpos_of_nonpos l (sub_nonpos.2 (depth_mono o (by linarith)))⟩
  have mem : y ∈ Icc (T.lo 1 : ℝ) (T.hi 1) := by simp [T.one]; grind
  have := v m i (r := ε / 2) (over_origin C T o) mem fun g => by linarith [le _ ⟨update_mem (centre_mem T) one_pos mem g, by simpa⟩]
  rw [near_one rfl o, one_mul, T.one.2.1, Rat.cast_one, mul_div_assoc] at this
  exact Val.mono this (by rw [nsmul_eq_mul] at big; linarith)

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem Attained.eliminate (a : Attained 𝒟 T (d + 1) u) (h : 𝒟.Solved j K) (c : ContinuousOn u (states T)) (two : 2 ≤ d) :
    ∃ v, ContinuousOn v (states T) ∧ Attained 𝒟 T d v ∧ ∀ s ∈ states T, ∃ g, u (update s d ((T.h d).eval j (s (T.k d)) (1 / 2, 1), g)) = v s := by
  have := isCompact_iff_compactSpace.1 (isCompact_states (T := T))
  have pos : 0 < d := by omega
  let y (s : ℕ → ℝ × G) := (T.h d).eval j (s (T.k d)) (s 0)
  have cy : Continuous fun x : ℝ × states T × G => y x.2.1 + x.1 := (continuousOn_eval _ _ _).domRestrict.fst'.snd'.add continuous_fst
  let f (x : ℝ × states T × G) := u (update x.2.1.1 d (y x.2.1 + x.1, x.2.2))
  have inside (x) : ∀ᶠ w : ℝ × states T × G in 𝓝 (0, x), y w.2.1 + w.1 ∈ Icc (T.lo d : ℝ) (T.hi d) :=
    cy.continuousAt.eventually_mem (Icc_mem_nhds_iff.2 (by simpa [y, x.1.2.1] using T.maps d two _ (x.1.2.2 _)))
  have cf (x) : ContinuousAt f (0, x) :=
    have m := (inside x).mono fun w k => update_mem w.2.1.2 pos k w.2.2
    (c _ m.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(Continuous.update (by fun_prop) d (cy.prodMk (by fun_prop))).tendsto _, m⟩)
  have c0 : Continuous fun x => f (0, x) := continuous_iff_continuousAt.2 fun x => (cf x).comp (by fun_prop)
  let v (s) := sInf ((fun g => u (update s d (y s + 0, g))) '' univ)
  have least (s : states T) : IsLeast ((fun g => f (0, s, g)) '' univ) (v s) := (isCompact_univ.image (c0.comp (by fun_prop))).isLeast_sInf (by simp [range_nonempty])
  have cv : ContinuousOn v (states T) := continuousOn_iff_continuous_domRestrict.2 (isCompact_univ.continuous_sInf (f := fun s g => f (0, s, g)) c0)
  refine ⟨v, cv, fun ε p => ?_, fun s m => by simpa [f, y, m.1] using (least ⟨s, m⟩).1⟩
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun κ x => y x.1 + κ ∈ Icc (T.lo d : ℝ) (T.hi d) ∧ f (0, x) < f (κ, x) + ε / 2)
    fun x _ => (inside x).and (c0.snd'.continuousAt.eventually_lt ((cf x).add continuousAt_const) (by simpa))
  obtain ⟨κ, k, H⟩ := nhds_basis_closedBall.eventually_iff.1 this
  filter_upwards [a _ (half_pos p), eventually_small (half_pos k),
    attains_of_sums T h (T.h d) (T.k_pos d two) (T.k_lt d two) (half_pos k) (cv.sub (continuousOn_const (c := ε)))] with δ a ⟨o, small⟩ sums
  obtain ⟨a, Z, e, z, big⟩ := a.cauchy pos o
  refine sums e z fun n => (big n).imp fun I => .imp fun X ⟨poly, eq, big⟩ => ⟨poly, eq, fun m i s p w => ?_⟩
  obtain ⟨σ, b, sign⟩ : ∃ σ ∈ closedBall 0 κ, m * σ = -(|(m : ℝ)| * κ) := by
    obtain e | e := abs_choice (m : ℝ) <;> [use -κ; use κ] <;> simp [e, abs_of_pos k]
  have mem := (H b (⟨s, w.mem⟩, 1) trivial).1
  refine Val.mono (big m i (r := v s - ε) w mem fun g => by linarith [(H b (⟨s, w.mem⟩, g) trivial).2, (least ⟨s, w.mem⟩).2 ⟨g, trivial, rfl⟩]) ?_
  have ex : excess T (T.h d) (T.k d) 0 s = y s - T.mid d := by rw [T.mid_eq d two, excess, (centre_mem T).1]; rfl
  have := depth_bounds o (pos_of_mem mem)
  have := depth_bounds (y := T.mid d) o (pos_of_mem ((centre_mem T).2 d))
  simp only [ex, sub_le_sub_iff_right, Pi.sub_apply, div_add' _ _ _ o.ne', div_le_div_iff_of_pos_right o]
  cases abs_cases (m : ℝ) <;> nlinarith

theorem Attained.exists_state_boundary_nonpos (a : Attained 𝒟 T d u) (h : 𝒟.Solved j K) (c : ContinuousOn u (states T)) (two : 2 ≤ d) (pos : 0 < η) (small : η < 1 / 4) :
    ∃ s ∈ states T, (∀ i < d, 2 ≤ i → (s i).1 = (T.h i).eval j (s (T.k i)) (1 / 2, 1)) ∧ ((s 1).1 = 1 - η ∨ (s 1).1 = 1 + η) ∧ u s ≤ 0 := by
  induction d, two using Nat.le_induction generalizing u with
  | base => exact (a.exists_le c pos small).imp fun s k => ⟨k.1, by omega, k.2⟩
  | succ d two q =>
    obtain ⟨v, c, a, e⟩ := a.eliminate h c two
    obtain ⟨s, m, eq, one, le⟩ := q a c
    obtain ⟨g, e⟩ := e s m
    refine ⟨_, update_mem m (by omega) (Ioo_subset_Icc_self (T.maps d two _ (m.2 _))) g, fun i l k => ?_, by rwa [update_of_ne (by omega)], e.trans_le le⟩
    rw [update_of_ne (a := T.k i) (by have := T.k_lt i k; omega)]
    obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 l
    exacts [by rw [update_of_ne l.ne, eq i l k], by simp]

end AnalyticTower

open AnalyticTower in
theorem Disc.Solved.exists_boundary_nonpos_of_harmonic {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {𝒟 : Disc F G} [𝒟.HasEquivalentFibres]
    {j K} (h : 𝒟.Solved j K) (T : Tower j) (u) : T.Harmonic u → ∀ η : ℚ, 0 < η → η < 1 / 4 → ∃ s ∈ T.boundarySolutions η, u s ≤ 0 := fun k η pos small => by
  let := Lie.invariantMetric G
  obtain ⟨d, two, e, a⟩ := ((eventually_ge_atTop 2).and ((harmonic_congr k).and (attained_add T h k))).exists
  obtain ⟨s, m, eq, one, le⟩ := (zero_add u ▸ a 0 continuousOn_const (attained_zero T (by omega))).exists_state_boundary_nonpos (η := η) h (harmonic_continuousOn k) two
    (mod_cast pos) (by rify at small; exact small)
  obtain ⟨s', solves, same⟩ := exists_solves m eq
  exact ⟨s', ⟨solves, same 1 two ▸ one⟩, (e _ _ same).trans_le le⟩

end GaussianFoundations.Laurent.Dirichlet
