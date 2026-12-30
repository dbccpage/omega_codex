import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local

open Cover Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {E : Bundle Λ} {T : Sites K Λ} {g : Gauge K}
  {bad : Finset ℕ} {Q : g.Form} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D : Pt K → ℝ}

theorem Gauge.eventually_abs_sub_le {f : Pt K → ℝ} (cont : Continuous f) (congr : ∀ {x y}, g.dist x y = 0 → f x = f y)
    (x : Pt K) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ g.ball x r, |f y - f x| ≤ ε := by
  obtain ⟨r₀, hr₀, far⟩ := ((isCompact_u_mem (x.u - 1) (x.u + 1)).inter_right
    (isClosed_le (f := fun _ => ε) (g := fun y => |f y - f x|) continuous_const (by fun_prop))).exists_forall_le'
    (f := g.dist x) (a := 0) (Gauge.lipschitz_dist x).continuous.continuousOn fun y hy =>
      (g.dist_nonneg x y).lt_of_ne' fun e => pos.not_ge (by simpa [congr e] using hy.2)
  filter_upwards [Ioo_mem_nhdsGT hr₀, Ioo_mem_nhdsGT one_pos] with r h₀ h₁ y (hy : g.dist x y < r)
  exact le_of_not_ge fun le => (far y ⟨Gauge.u_mem_of_dist_le (hy.trans h₁.2).le, le⟩).not_gt (hy.trans h₀.2)

theorem Gauge.IsDivisor.exists_chain (hD : g.IsDivisor D) {ρ : Pt K → ℝ} (pos : ∀ x, 0 < ρ x) (s : Finset (Pt K))
    (cover : ∀ y, D y ≠ 0 → ∃ x ∈ s, g.dist x y ≤ ρ x / 2) :
    ∃ (m : ℕ) (P : ℕ → Pt K → ℝ), P 0 = 0 ∧ P m = D ∧ (∀ k, g.IsDivisor (P k) ∧ P k ≤ D) ∧
      ∀ k < m, P k ≤ P (k + 1) ∧ ∃ x ∈ s, Function.support (P (k + 1) - P k) ⊆ g.ball x (ρ x) := by
  induction s using Finset.cons_induction generalizing D with
  | empty => exact ⟨0, 0, rfl, funext fun y => Eq.symm (by simpa using cover y), fun _ => ⟨.zero, hD.nonneg⟩, by simp⟩
  | cons x s _ ih =>
    obtain ⟨c, le⟩ := hD.continuous.bounded_above_of_compact_support hD.hasCompactSupport
    have hr := half_pos (pos x)
    have hξ := hD.inf ((Gauge.isDivisor_plateau (x := x) hr).smul ((norm_nonneg _).trans (le 1)))
    obtain ⟨m, P, first, last, div, step⟩ := ih (hD.sub hξ inf_le_left) fun y ne => by
      have lt : c * g.plateau x (ρ x / 2) y < D y := by simpa [sub_eq_zero] using ne
      obtain ⟨w, mem, near⟩ := cover y (lt.trans_le' (mul_nonneg ((norm_nonneg _).trans (le 1)) Gauge.plateau_nonneg)).ne'
      refine ⟨w, (Finset.mem_cons.1 mem).resolve_left ?_, near⟩
      rintro rfl
      rw [Gauge.plateau_eq_one hr near, mul_one] at lt
      exact lt.not_ge (le_of_abs_le (le y))
    have below k : P k ≤ D := (div k).2.trans (sub_le_self _ hξ.nonneg)
    refine ⟨m + 1, fun k => if k ≤ m then P k else D, by simpa, by simp, fun k => ?_, fun k hk => ?_⟩
    · beta_reduce; split_ifs
      exacts [⟨(div k).1, below k⟩, ⟨hD, le_rfl⟩]
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
    · simp only [if_pos lt.le, if_pos (Nat.add_one_le_of_lt lt)]
      exact (step k lt).imp_right fun ⟨w, mem, sub⟩ => ⟨w, Finset.mem_cons_of_mem mem, sub⟩
    simp only [le_refl, if_true, if_neg (Nat.not_add_one_le_self k)]
    refine ⟨below k, x, by simp, fun y ne => (Gauge.dist_lt_of_plateau_ne hr fun e => ne ?_).trans_eq (by ring)⟩
    simpa [last, e] using hD.nonneg y

variable (Q) in
theorem Gauge.IsDivisor.eventually_small (hD : g.IsDivisor D) {C : Set (Pt K)} (hC : IsCompact C) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, g.Lipschitz ε ((n : ℝ)⁻¹ • D) ∧ (∀ y, ((n : ℝ)⁻¹ • D) y ≤ ε) ∧ ∀ y ∈ C, |Q ((n : ℝ)⁻¹ • D) y| ≤ ε := by
  have ev (c : ℝ) : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * c ≤ ε :=
    (tendsto_inv_atTop_nhds_zero_nat.mul_const c).eventually_le_const (by simpa)
  obtain ⟨A, lip⟩ := hD.lipschitz
  obtain ⟨c, le⟩ := hD.continuous.bounded_above_of_compact_support hD.hasCompactSupport
  obtain ⟨q, form⟩ := hC.exists_bound_of_continuousOn (Q.continuous' hD).continuousOn
  filter_upwards [ev A, ev c, ev q] with n hA hc hq
  have n0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  refine ⟨(lip.smul n0).mono hA, fun y => (mul_le_mul_of_nonneg_left (le_of_abs_le (le y)) n0).trans hc, fun y hy => ?_⟩
  rw [Q.map_smul hD n0, abs_mul, abs_of_nonneg n0]
  exact (mul_le_mul_of_nonneg_left (form y hy) n0).trans hq

theorem Sites.IsCurve.exists_path (h : T.IsCurve bad Q d S) (hL : g.IsDivisor L) {A θ : ℝ} (hA : 0 ≤ A)
    (hD : IsLip g A D) (adm : Admissible d (L + D)) (pos : 0 < θ) :
    ∃ p : Path g (A + 1) θ D, ∀ j < p.length, ∃ t ∈ Icc (0 : ℝ) 1,
      SlopesLE Bundle.Sub.deg (S (L + p.divisor (j + 1))) (S (L + p.divisor j))
        (d * (p.point j).freq - (Q L (p.point j) + t * Q D (p.point j)) + θ) ∧
      (d * (p.point j).freq - (Q L (p.point j) + t * Q D (p.point j)) - θ) *
          ∫ x, (p.divisor (j + 1) - p.divisor j) x ≤
        d * ((S (L + p.divisor j)).deg - (S (L + p.divisor (j + 1))).deg) := by
  have dD : g.IsDivisor D := ⟨hD.nonneg, hD.hasCompactSupport, _, hD.lipschitz⟩
  obtain ⟨ε, hε, ε₁, εθ⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ θ / 5 := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  choose ρ hρ nearL nearD nearF using fun x => (Eventually.and (Ioo_mem_nhdsGT pos) <|
    (g.eventually_abs_sub_le (Q.continuous' hL) (Q.congr' hL) x hε).and <|
    (g.eventually_abs_sub_le (Q.continuous' dD) (Q.congr' dD) x hε).and <|
    g.eventually_abs_sub_le (f := fun y => d * y.freq) (continuous_const.mul TowerGroup.continuous_frequency₂) (fun {x y} e => by
      have : y.u = x.u := by simpa using Gauge.u_mem_of_dist_le e.le
      simp [Pt.freq, this]) x hε).exists
  obtain ⟨s, sub, cover⟩ := hD.hasCompactSupport.isCompact.elim_nhds_subcover (fun x => g.ball x (ρ x / 2))
    fun x _ => (g.isOpen_ball ..).mem_nhds (by simpa [Gauge.ball] using (hρ x).1)
  obtain ⟨m, P, first, last, div, step⟩ := dD.exists_chain (fun x => (hρ x).1) s fun y ne =>
    let ⟨x, hx, lt⟩ := mem_iUnion₂.1 (cover (subset_tsupport _ ne)); ⟨x, hx, le_of_lt lt⟩
  have zero : IsLip g (A + 1) 0 := ⟨le_rfl, .zero, Gauge.lipschitz_const 0 (by positivity)⟩
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨⟨0, 0, 1, rfl, first.symm.trans last, fun _ _ => zero, by simp, by simp⟩, by simp⟩
  choose! mono x mem supp using step
  have piece k (hk : k < m) := (div (k + 1)).1.sub (div k).1 (mono k hk)
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop 0).and <| (finite_Iio m).eventually_all.2 fun k hk =>
    ((div k).1.eventually_small Q hD.hasCompactSupport hε).and ((piece k hk).eventually_small Q hD.hasCompactSupport hε)).exists
  have n0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have lt j : j % m < m := Nat.mod_lt j hm
  let t (j : ℕ) : ℝ := (j / m : ℕ) / n
  let F j := t j • D + (n : ℝ)⁻¹ • P (j % m)
  let ξ j := (n : ℝ)⁻¹ • (P (j % m + 1) - P (j % m))
  have t0 j : 0 ≤ t j := by positivity
  have t1 j (hj : j ≤ m * n) : t j ≤ 1 := div_le_one_of_le₀ (mod_cast Nat.div_le_of_le_mul hj) n.cast_nonneg
  have dF j : g.IsDivisor (F j) := (dD.smul (t0 j)).add ((div _).1.smul n0)
  have dξ j : g.IsDivisor (ξ j) := (piece _ (lt j)).smul n0
  have succ j : F (j + 1) = F j + ξ j := by
    have := Nat.mod_add_div j m
    obtain e | e := (Nat.add_one_le_of_lt (lt j)).eq_or_lt
    · obtain ⟨e₁, e₂⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / m + 1) hm).2 ⟨by linarith, hm⟩
      simp only [F, ξ, t, e₁, e₂, e, first, last]; push_cast; module
    · obtain ⟨e₁, e₂⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / m) hm).2 ⟨by linarith, e⟩
      simp only [F, ξ, t, e₁, e₂]; module
  have stop : F (m * n) = D := by simp [F, t, first, hm.ne', hn.ne']
  have ball j y (ne : ξ j y ≠ 0) : y ∈ g.ball (x (j % m)) (ρ (x (j % m))) := supp _ (lt j) (right_ne_zero_of_mul ne)
  refine ⟨⟨m * n, F, fun j => x (j % m), by simp [F, t, first], stop, fun j hj => ⟨(dF j).nonneg, (dF j).hasCompactSupport,
    ((hD.lipschitz.smul (t0 j)).add (small _ (lt j)).1.1).mono (add_le_add (mul_le_of_le_one_left hA (t1 j hj)) ε₁)⟩,
    fun j _ => ?_, fun j _ => sub _ (mem _ (lt j))⟩, fun j hj => ⟨t j, ⟨t0 j, t1 j hj.le⟩, ?_⟩⟩
  · rw [succ, add_sub_cancel_left]
    exact ⟨⟨(dξ j).nonneg, (dξ j).hasCompactSupport, (small _ (lt j)).2.1.mono (by linarith)⟩,
      fun y => ((small _ (lt j)).2.2.1 y).trans (by linarith), fun y ne => lt_trans (ball j y ne) (hρ _).2⟩
  have below : F j + ξ j ≤ D := (succ j).ge.trans <| le_of_le_of_eq
    (monotone_nat_of_le_succ (fun j => (le_add_of_nonneg_right (dξ j).nonneg).trans (succ j).ge) hj) stop
  have adm : Admissible d (L + F j + ξ j) := adm.imp fun c k => ⟨k.1, by grw [add_assoc, below]; exact k.2.1, k.2.2⟩
  have key u (hu : u ∈ Icc (0 : ℝ) 1) y (hy : 0 < ξ j y) : |d * y.freq - (Q (L + F j) y + u * Q (ξ j) y) -
      (d * (x (j % m)).freq - (Q L (x (j % m)) + t j * Q D (x (j % m))))| ≤ θ := by
    have inside : y ∈ tsupport D := subset_tsupport _ ((add_pos_of_nonneg_of_pos ((dF j).nonneg y) hy).trans_le (below y)).ne'
    have mul {u a : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (le : |a| ≤ ε) : -ε ≤ u * a ∧ u * a ≤ ε := by
      grw [← abs_le, abs_mul, abs_of_nonneg hu.1, hu.2, le, one_mul]
    have := abs_le.1 (nearL _ y (ball j y hy.ne'))
    have := abs_le.1 (nearF _ y (ball j y hy.ne'))
    have := mul ⟨t0 j, t1 j hj.le⟩ (nearD _ y (ball j y hy.ne'))
    have := abs_le.1 ((small _ (lt j)).1.2.2 y inside)
    have := mul (a := Q (ξ j) y) hu ((small _ (lt j)).2.2.2 y inside)
    rw [Q.map_add hL (dF j), Q.map_add (dD.smul (t0 j)) ((div _).1.smul n0), Q.map_smul dD (t0 j), abs_le]
    constructor <;> linarith
  dsimp only
  rw [succ, add_sub_cancel_left, ← add_assoc L (F j)]
  exact ⟨h.slopesLE (hL.add (dF j)) (dξ j) adm fun u hu y hy => by linarith [(abs_le.1 (key u hu y hy)).2],
    h.le_deg (hL.add (dF j)) (dξ j) adm fun u hu y hy => by linarith [(abs_le.1 (key u hu y hy)).1]⟩

end FontaineMazurTheory.Local
