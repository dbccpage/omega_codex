import Gln.PadicHodgeTheory.DeRham.Global.MaximumPrincipleOneFrequency
import Gln.Reciprocity.FontaineMazur.Local.Transport.Comparison

noncomputable section

open MeasureTheory Set Real Filter FontaineMazurTheory FontaineMazurTheory.Local

namespace GlobalDeRham

open FontaineMazurTheory.Local.Principle
open scoped NNReal

namespace MaxPrinciple

theorem depths_one {A k a c δ : ℝ} {m C : ℕ} (A1 : 1 ≤ A) (large : 3 * A ≤ k) (lt : m + 1 ≤ C) (c1 : 1 ≤ c)
    (ac : a ≤ c) (δ0 : 0 < δ) (le : δ ≤ a / (c * k ^ C)) :
    A * δ ≤ A * exp (-1) ∧ A * δ ≤ 1 / (3 * c) * (k ^ m)⁻¹ * a ∧ 1 / (3 * c) * c ≤ A * exp (-1) := by
  have k3 : 3 ≤ k := by linarith
  have c0 : 0 < c := by linarith
  have km : 1 ≤ k ^ m := one_le_pow₀ (by linarith)
  have kC : k ^ m * k ≤ k ^ C := by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) lt
  have e3 : 1 / 3 ≤ exp (-1) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])
  have kC0 : 0 < k ^ C := by positivity
  rw [le_div_iff₀ (by positivity)] at le
  have h₁ : δ * k ^ C ≤ 1 := le_of_mul_le_mul_left (by linarith) c0
  have h₂ : (3 : ℝ) ≤ k ^ C := by nlinarith
  refine ⟨mul_le_mul_of_nonneg_left (by nlinarith) (by linarith), ?_, ?_⟩
  · have h₃ : k ^ m * (3 * A) ≤ k ^ C := (mul_le_mul_of_nonneg_left large (by linarith)).trans kC
    have h₄ : δ * (c * (k ^ m * (3 * A))) ≤ a := le_trans (by gcongr) le
    rw [show 1 / (3 * c) * (k ^ m)⁻¹ * a = a / (3 * c * k ^ m) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  · rw [show 1 / (3 * c) * c = 1 / 3 by field_simp]
    nlinarith

theorem depths_step {A k a c p : ℝ} {m C : ℕ} (A1 : 1 ≤ A) (large : A ≤ k) (lt : m + 1 ≤ C) (a0 : 0 < a)
    (p0 : 0 < p) (le : a ≤ p * c) :
    0 ≤ c ∧ A * (a / k ^ C) ≤ A * (p * c) ∧ A * (a / k ^ C) ≤ 1 * (k ^ m)⁻¹ * a * 1 ∧ 1 * c * p ≤ A * (p * c) := by
  have k1 : 1 ≤ k := A1.trans large
  have km : 1 ≤ k ^ m := one_le_pow₀ k1
  have kC : k ^ m * k ≤ k ^ C := by rw [← pow_succ]; exact pow_le_pow_right₀ k1 lt
  have c0 : 0 < c := (pos_iff_pos_of_mul_pos (a0.trans_le le)).1 p0
  refine ⟨c0.le, mul_le_mul_of_nonneg_left ((div_le_self a0.le (one_le_pow₀ k1)).trans le) (by linarith), ?_, ?_⟩
  · have h : k ^ m * A ≤ k ^ C := (mul_le_mul_of_nonneg_left large (by linarith)).trans kC
    calc A * (a / k ^ C) ≤ A * (a / (k ^ m * A)) := by gcongr
      _ = _ := by field_simp
  · nlinarith [mul_pos p0 c0]

theorem half_le_mul_log {q n : ℕ} (hq : 1 < q) (hn : 1 ≤ n) : 1 / 2 ≤ n * log q := by
  have two : log 2 ≤ log q := log_le_log two_pos (mod_cast hq)
  have n1 : (1 : ℝ) ≤ n := mod_cast hn
  nlinarith [log_two_gt_d9]

theorem exp_mul_log {q : ℕ} (hq : 1 < q) (n : ℕ) : exp (n * log q) = (q : ℝ) ^ n := by
  rw [exp_nat_mul, exp_log (by positivity)]

theorem one_div_pow_pow (k : ℝ) (A C : ℕ) : (1 / k ^ A) ^ C = (k ^ (A * C))⁻¹ := by
  rw [one_div, inv_pow, pow_mul]

theorem le_add_mul_of_div_le {s t n A C : ℝ} (A0 : 0 < A) (n0 : 0 ≤ n) (hC : 960 * A ≤ C)
    (h : s / A ≤ t / A + 6 * (2 * (40 * 1) + 2 * (40 * 1)) * n) : s ≤ t + C * n := by
  rw [div_add' _ _ _ A0.ne', div_le_div_iff_of_pos_right A0] at h
  nlinarith

theorem isMean_point {X : Type} {s : Set X} {x : X} (h : x ∈ s) : IsMean s fun f => f x :=
  ⟨Unit, Finset.univ, fun _ => 1, fun _ => x, fun _ _ => ⟨zero_le_one, h⟩, by simp, fun f => by simp⟩

section Summand

variable {Λ : DepthSpace} {G : Ground Λ}

open MetricLattice in
theorem moves_self {δ δ' : Λ} {ω ε : ℝ} {B A : Set (RealFiltration G.Sub)} (h : Bridges δ' δ ω ε B A)
    {w w' : RealFiltration G.Sub} (hw : w' ∈ near ω ε {w}) : Moves δ' δ ω ε {w} {w} := by
  have pos : 0 < ε * ω := mul_pos h.pos.2.2.2 h.pos.2.2.1
  refine ⟨h.pos, _, _, isMean_point hw, isMean_point hw, le_add_of_nonneg_right pos.le, fun X S _ z ρ _ => ?_⟩
  have deeper := h.deeper (.indicator S) (G.tensor.sum w' z)
  have error := mul_nonneg pos.le (sub_nonneg.2 (val_le_one X))
  exact (sub_le_sub_right deeper _).trans (le_add_of_nonneg_right error)

theorem eventually_near {K : Type} [Group K] [TowerGroup K] {T : Sites K Λ} {g : Gauge K} {ε M : ℝ}
    {y : Pt K → RealFiltration G.Sub} (h : IsAnalytic T g ε M y) : ∀ᶠ l : ℝ in atTop, ∀ γ : K,
      ∃ w', w' ∈ near (2 * (40 * ε) / (60 * M)) (2 * (40 * ε)) {y ⟨l, γ⟩} := by
  obtain ⟨k, sections⟩ := exists_sections
  obtain ⟨-, S, -, far, -⟩ := sections h
  obtain ⟨M0, p0, -, pε, -⟩ := h.ratio
  have ε0 : 0 < ε := p0.trans_le pε
  have compact : IsCompact (range fun γ : K => (⟨0, γ⟩ : Pt K)) :=
    isCompact_range (TowerGroup.continuous_mk continuous_const continuous_id)
  have lip : IsLip g 0 (0 : Pt K → ℝ) := ⟨le_rfl, HasCompactSupport.zero, fun _ _ => by simp⟩
  have sub : tsupport (0 : Pt K → ℝ) ⊆ range fun γ : K => (⟨0, γ⟩ : Pt K) := by simp [tsupport]
  have bound : 2 * (40 * ε) / (2 * (40 * ε) / (60 * M)) = 60 * M := by field_simp
  filter_upwards [@far _ 0 0 ∅ 1 1 compact lip sub MeasurableSet.empty (by simp) one_pos one_pos] with l hl γ
  obtain ⟨η, m, close, -⟩ := hl
  obtain ⟨bounded, d, -⟩ := close ⟨l, γ⟩ ⟨⟨0, γ⟩, ⟨γ, rfl⟩, Pt.ext (add_zero l) (one_mul γ)⟩
  refine ⟨η ⟨l, γ⟩, ?_, _, mem_singleton _, d.trans (by linarith)⟩
  rw [bound]
  exact bounded

variable [Registers G] {ι X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

theorem pair_le_of_bridges {δ δ' : Λ} {ω ε : ℝ} {z x : ι → Registers.Point G X} {J : Set ι} {w : Registers.Point G Y}
    {w' : RealFiltration G.Sub} (h : Bridges δ' δ ω ε ((fun j => (z j).filt) '' J) ((fun j => (x j).filt) '' J))
    (hw : w' ∈ near ω ε {w.filt}) (u : Registers.Point G (X × Y)) : ∃ j ∈ J, ∃ j' ∈ J,
      (G.pairingAt δ').pair u ((z j).sum w) ≤ (G.pairingAt δ).pair u ((x j').sum w) + 6 * (ε + ε) * ‖u‖ := by
  have stay : Moves δ' δ ω ε (Registers.Point.filt '' {w}) (Registers.Point.filt '' {w}) := by
    rw [image_singleton]
    exact moves_self h hw
  obtain ⟨_, ⟨_, ⟨j, hj, rfl⟩, b, hb, rfl⟩, _, ⟨_, ⟨j', hj', rfl⟩, b', hb', rfl⟩, le⟩ :=
    (h.points.pointSum stay).exists_pair_le u
  rw [mem_singleton_iff.1 hb, mem_singleton_iff.1 hb'] at le
  exact ⟨j, hj, j', hj', le⟩

variable {K : Type} [Group K] [TowerGroup K] {T : Sites K Λ} {q A : ℕ} {𝒱 : Set T.Place}

theorem pair_scale (band : T.IsBand q 𝒱) (A0 : 0 < A) {s : ℝ} (s0 : 0 < s) (u : G.points.Point (X × Y))
    (a : G.points.Point X) (b : G.points.Point Y) :
    (G.pairingAt ((A * s) • T.depth 𝒱)).pair u (G.points.sum ((A : ℝ≥0)⁻¹ • a) ((A : ℝ≥0)⁻¹ • b)) =
      (G.pairingAt (s • T.depth 𝒱)).pair u (G.points.sum a b) / A := by
  have A0' : (0 : ℝ) < A := mod_cast A0
  have pos := band.smul_pos (δ := A * s) (by positivity)
  rw [← G.points.smul_sum, Ground.pairingAt_pair pos, Ground.pairingAt_pair (band.smul_pos s0), div_div]
  refine congrArg₂ _ ((pairing_smul_right pos.le _ (Registers.Point.filt _) _).trans ?_) (by simp only [size_smul]; ring)
  have e : (((A : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (A * s) = s := by
    push_cast
    field_simp
  rw [smul_smul, e]

theorem pair_le_scaled (band : T.IsBand q 𝒱) (A0 : 0 < A) {s t s' t' ω C : ℝ} (s0 : 0 < s) (t0 : 0 < t)
    (es : s' = A * s) (et : t' = A * t) (hC : 960 * (A : ℝ) ≤ C) (z x : ι → G.points.Point X) {J : Set ι}
    (w : G.points.Point Y) {w' : RealFiltration G.Sub}
    (h : Bridges (s' • T.depth 𝒱) (t' • T.depth 𝒱) ω (2 * (40 * 1))
      ((fun j => Registers.Point.filt ((A : ℝ≥0)⁻¹ • z j)) '' J) ((fun j => Registers.Point.filt ((A : ℝ≥0)⁻¹ • x j)) '' J))
    (hw : w' ∈ near ω (2 * (40 * 1)) {Registers.Point.filt ((A : ℝ≥0)⁻¹ • w)}) (u : G.points.Point (X × Y)) :
    ∃ j ∈ J, ∃ j' ∈ J, (G.pairingAt (s • T.depth 𝒱)).pair u (G.points.sum (z j) w) ≤
      (G.pairingAt (t • T.depth 𝒱)).pair u (G.points.sum (x j') w) + C * ‖u‖ := by
  subst es et
  obtain ⟨j, hj, j', hj', le⟩ := pair_le_of_bridges (z := fun j => (A : ℝ≥0)⁻¹ • z j) (x := fun j => (A : ℝ≥0)⁻¹ • x j)
    (w := (A : ℝ≥0)⁻¹ • w) h hw u
  have n0 : 0 ≤ ‖u‖ := dist_nonneg
  refine ⟨j, hj, j', hj', le_add_mul_of_div_le (A := A) (mod_cast A0) n0 hC ?_⟩
  rw [← pair_scale band A0 s0, ← pair_scale band A0 t0]
  exact le

end Summand

theorem u_eq_zero {K : Type} [Group K] [TowerGroup K] {q : ℕ} {κ : Measure (Pt K)} (h : IsPrimeKernel q κ) {ψ : Pt K}
    (mem : ψ ∈ localSet κ) (small : |ψ.u| < 1 / 4) : ψ.u = 0 := by
  refine h.u_eq (φ := 1) (.inl rfl) mem ?_
  have := half_le_mul_log h.one_lt (le_refl 1)
  rw [Nat.cast_one, one_mul] at this
  rw [Pt.one_u, sub_zero]
  linarith

section RankZero

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} {T : Tower K Ω G} {q : ℕ} {N : Level Ω} {M : ℝ≥0}

theorem lieDist_zero (rank : T.rank = 0) (a b : K) : T.lieDist a b = 0 :=
  (T.lieDist_eq_zero a b).2 (Matrix.ext fun i _ => absurd (i.2.trans_eq rank) (Nat.not_lt_zero _))

theorem len_of_mem (rank : T.rank = 0) (φ : Pt K) (h : T.gal φ.sheet ∈ N) :
    (T.gauge N M).len φ = (1 + M) * |φ.u| := by
  rw [Tower.gauge_len, lieDist_zero rank, if_pos h, mul_zero, add_zero, add_zero]

theorem len_of_notMem (rank : T.rank = 0) (φ : Pt K) (h : T.gal φ.sheet ∉ N) :
    (T.gauge N M).len φ = (1 + M) * |φ.u| + 1 := by
  rw [Tower.gauge_len, lieDist_zero rank, if_neg h, mul_zero, add_zero]

theorem kernel_le_nontrivialOnLevelPoints {κ : Measure (Pt K)} (h : IsPrimeKernel q κ) (J : Subgroup K) :
    κ {φ | |φ.u| ≤ 1 / 8 ∧ φ.sheet ∈ J ∧ φ.sheet ∉ N.toSubgroup.comap T.gal} ≤ κ (T.nontrivialOnLevelPoints N) := by
  refine (measure_inter_localSet _ _).symm.trans_le (measure_mono ?_)
  rintro ψ ⟨⟨small, -, out⟩, mem⟩
  exact ⟨u_eq_zero h mem (small.trans_lt (by norm_num)), out⟩

theorem coset_subset_nontrivialOnLevelPoints {J : Subgroup K} {x : K} (sub : ∀ κ, T.gal κ ∈ N → κ ∈ J) (out : x ∉ J) :
    {φ : Pt K | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J} ⊆ T.nontrivialOnLevelPoints N := by
  rintro φ ⟨zero, mem⟩
  exact ⟨zero, fun h => out (inv_mem_iff.1 ((mul_mem_cancel_right (sub _ h)).1 mem))⟩

theorem isMove_step (rank : T.rank = 0) {J : Subgroup K} {x : K} {n : ℕ} {a c θ δ δ' : ℝ} {𝒱 : Set T.Place}
    (normal : J.Normal) (sub : ∀ κ, T.gal κ ∈ N → κ ∈ J) (hq : 1 < q) (n1 : 1 ≤ n) (θ0 : 0 ≤ θ) (c0 : 0 ≤ c)
    (h₁ : δ ≤ 1 * θ * a * 1) (h₂ : 1 * c * q ^ n ≤ δ')
    (mass : ∀ v ∈ 𝒱, IsPrimeKernel q (T.kernel v) ∧ .ofReal a ≤ T.kernel v {φ | φ.u = n * log q ∧ φ.sheet * x ∈ J} ∧
      T.kernel v {φ | φ.u = 0 ∧ φ.sheet ∈ J ∧ T.gal φ.sheet ∉ N} ≤ .ofReal c) :
    IsMove T.toSites (T.gauge N M) 𝒱 J ⟨0, x⟩ ⟨n * log q, 1⟩ θ δ δ' := by
  refine ⟨fun j _ => ?_, fun j hj => normal.conj_mem' j hj _, ?_, 1, a, c, one_pos, le_rfl, c0, ?_, ?_,
    fun v hv => ⟨(mass v hv).2.1.trans (measure_mono ?_), le_trans ?_ (mass v hv).2.2⟩⟩
  · by_cases h : T.gal j ∈ N
    · exact .inl ((len_of_mem rank ⟨0, j⟩ h).trans (by simp))
    · exact .inr ((len_of_notMem rank ⟨0, j⟩ h).ge.trans' (by simp))
  · exact (zero_add _).trans_le (half_le_mul_log hq n1)
  · rw [Pt.frequency_mk, exp_zero]
    exact h₁
  · rw [Pt.frequency_mk, exp_mul_log hq]
    exact h₂
  · rintro φ ⟨hu, hs⟩
    refine ⟨_, hs, ?_⟩
    have e : ((⟨0, φ.sheet * x⟩ : Pt K) * ((⟨n * log q, 1⟩ : Pt K) * (⟨0, x⟩ : Pt K)⁻¹)) = φ := by
      ext <;> simp [hu]
    rw [e, Gauge.dist, inv_mul_cancel, Gauge.len_one]
    exact θ0
  · refine (measure_inter_localSet _ _).symm.trans_le (measure_mono ?_)
    rintro ψ ⟨⟨j, hj, long, close⟩, mem⟩
    have out : T.gal j ∉ N := fun h => by
      have zero : (T.gauge N M).len ⟨0, j⟩ = 0 := (len_of_mem rank ⟨0, j⟩ h).trans (by simp)
      linarith
    replace close : (T.gauge N M).len ((⟨0, j⟩ : Pt K)⁻¹ * ψ) < 1 / 4 := close
    have inside : T.gal (j⁻¹ * ψ.sheet) ∈ N := by
      by_contra h
      rw [len_of_notMem rank ((⟨0, j⟩ : Pt K)⁻¹ * ψ) h] at close
      have : 0 ≤ (1 + (M : ℝ)) * |((⟨0, j⟩ : Pt K)⁻¹ * ψ).u| := by positivity
      linarith
    have small : |ψ.u| < 1 / 4 := by simpa using ((T.gauge N M).abs_u_le _).trans_lt close
    refine ⟨u_eq_zero (mass v hv).1 mem small, (mul_mem_cancel_left (J.inv_mem hj)).1 (sub _ inside), fun h => out ?_⟩
    rw [map_mul, map_inv] at inside
    exact inv_mem_iff.1 ((mul_mem_cancel_right h).1 inside)

end RankZero

end MaxPrinciple

open GlobalDeRham.MaxPrinciple

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {N N' : ℕ → Level Ω}
  {V W : ℕ → Type} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)] [∀ k, Finite (W k)] [∀ k, Nonempty (W k)]
  {y : ∀ k, Pt K → G.points.Point (V k)} {w : ∀ k, Pt K → G.points.Point (W k)}

theorem MaxPrinciple.exists_scaling (rank : T.rank = 0) (hy : T.IsRegularFamily N 1 y) (hw : T.IsRegularFamily N' 1 w) :
    ∃ A : ℕ, 0 < A ∧ ∃ M M' : ℕ → ℝ≥0, ∀ᶠ k : ℕ in atTop,
      (IsAnalytic T.toSites (T.gauge (N k) (M k)) 1 (k ^ A) fun x => Registers.Point.filt ((A : ℝ≥0)⁻¹ • y k x)) ∧
      IsAnalytic T.toSites (T.gauge (N' k) (M' k)) 1 (k ^ A) fun x => Registers.Point.filt ((A : ℝ≥0)⁻¹ • w k x) := by
  obtain ⟨M, -, curves, hy⟩ := hy.exists_precision (.inl ⟨rank, rfl⟩)
  obtain ⟨M', -, curves', hw⟩ := hw.exists_precision (.inl ⟨rank, rfl⟩)
  obtain ⟨A, A0, hy, hw⟩ := ((eventually_gt_atTop 0).and
    ((hy.eventually_isAnalytic curves).and (hw.eventually_isAnalytic curves'))).exists
  exact ⟨A, A0, M, M', hy.and hw⟩

theorem one_frequency (rank : T.rank = 0) (hy : T.IsRegularFamily N 1 y) (hw : T.IsRegularFamily N' 1 w) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (J : Subgroup K) (x : K) (a c δ : ℝ) (𝒱 : Set T.Place),
      (∀ κ, T.gal κ ∈ N k → κ ∈ J) → x ∉ J → 1 ≤ c → T.IsBand q 𝒱 →
      (∀ v ∈ 𝒱, IsPrimeKernel q (T.kernel v) ∧ .ofReal a ≤ T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J} ∧
        T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal c) → 0 < δ → δ ≤ a / (c * k ^ C) →
      ∀ᶠ l : ℝ in atTop, ∀ (γ : K) (u : G.points.Point (V k × W k)), ∃ j ∈ J, ∃ j' ∈ J,
        (G.pairingAt (exp (l - 1) • T.depth 𝒱)).pair u (G.points.sum (y k ⟨l, j⟩) (w k ⟨l, γ⟩)) ≤
        (G.pairingAt ((exp l * δ) • T.depth 𝒱)).pair u (G.points.sum (y k ⟨l, x * j'⟩) (w k ⟨l, γ⟩)) + C * ‖u‖ := by
  obtain ⟨A, A0, M, M', analytic⟩ := exists_scaling rank hy hw
  obtain ⟨C₀, bridges⟩ := eventually_bridges_one.exists
  have A1 : (1 : ℝ) ≤ A := mod_cast A0
  have hC : 960 * (A : ℝ) ≤ (A * C₀ + 1 + 960 * A : ℕ) := mod_cast Nat.le_add_left _ _
  refine ⟨A * C₀ + 1 + 960 * A, ?_⟩
  filter_upwards [analytic, tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * A : ℝ)]
    with k analytic large J x a c δ 𝒱 sub out c1 band mass δ0 le
  have c0 : 0 < c := one_pos.trans_le c1
  obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero band.ne_zero
  have ac : a ≤ c := (ENNReal.ofReal_le_ofReal_iff c0.le).1
    ((mass v hv).2.1.trans ((measure_mono (coset_subset_nontrivialOnLevelPoints sub out)).trans (mass v hv).2.2))
  obtain ⟨d₁, d₂, d₃⟩ := depths_one (m := A * C₀) A1 large (Nat.le_add_right _ _) c1 ac δ0 le
  rw [← one_div_pow_pow] at d₂
  have normal : ((N k).toSubgroup.comap T.gal).Normal := (N k).isNormal'.comap T.gal
  have isOpen : IsOpen ((N k).toSubgroup.comap T.gal : Set K) := (N k).isOpen.preimage T.continuous_gal
  have b1 : 1 ≤ 1 + (M k : ℝ) := le_add_of_nonneg_right (M k).coe_nonneg
  have small : 1 / (3 * c) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have bridge := bridges (T := T.toSites) (g := T.gauge (N k) (M k)) (J := J) (x := x) (𝒱 := 𝒱) (a := a) (ϑ := 1 / (3 * c))
    (δ := A * δ) normal isOpen b1
    (fun φ => by
      by_cases h : φ.sheet ∈ (N k).toSubgroup.comap T.gal
      · rw [if_pos h, add_zero]
        exact len_of_mem rank φ h
      · rw [if_neg h]
        exact len_of_notMem rank φ h)
    analytic.1 (fun κ h => sub κ h) out ⟨band.measurableSet, band.real_pos⟩ c0.le
    (fun v hv => ⟨(mass v hv).2.1, (kernel_le_nontrivialOnLevelPoints (mass v hv).1 J).trans (mass v hv).2.2⟩)
    (by positivity) small (by positivity) d₁ d₂ d₃
  filter_upwards [bridge, eventually_near analytic.2] with l bridge close γ u
  obtain ⟨w', close⟩ := close γ
  have es : exp l * (A * exp (-1)) = A * exp (l - 1) := by rw [sub_eq_add_neg, exp_add]; ring
  have et : exp l * (A * δ) = A * (exp l * δ) := by ring
  exact pair_le_scaled band A0 (exp_pos _) (by positivity) es et hC (fun j => y k ⟨l, j⟩) (fun j => y k ⟨l, x * j⟩)
    (w k ⟨l, γ⟩) bridge close u

theorem frobenius_step (rank : T.rank = 0) (hy : T.IsRegularFamily N 1 y) (hw : T.IsRegularFamily N' 1 w) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (J : Subgroup K) (x : K) (n : ℕ) (a c : ℝ) (𝒱 : Set T.Place), J.Normal →
      (∀ κ, T.gal κ ∈ N k → κ ∈ J) → 1 ≤ n → 0 < a → a ≤ q ^ n * c → T.IsBand q 𝒱 →
      (∀ v ∈ 𝒱, IsPrimeKernel q (T.kernel v) ∧ .ofReal a ≤ T.kernel v {φ | φ.u = n * log q ∧ φ.sheet * x ∈ J} ∧
        T.kernel v {φ | φ.u = 0 ∧ φ.sheet ∈ J ∧ T.gal φ.sheet ∉ N k} ≤ .ofReal c) →
      ∀ᶠ l : ℝ in atTop, ∀ u : G.points.Point (V k × W k), ∃ j ∈ J, ∃ j' ∈ J,
        (G.pairingAt ((exp l * (q ^ n * c)) • T.depth 𝒱)).pair u
          (G.points.sum (y k ⟨l + n * log q, j⟩) (w k ⟨l + n * log q, 1⟩)) ≤
        (G.pairingAt ((exp l * (a / k ^ C)) • T.depth 𝒱)).pair u
          (G.points.sum (y k ⟨l, j' * x⟩) (w k ⟨l + n * log q, 1⟩)) + C * ‖u‖ := by
  obtain ⟨A, A0, M, M', analytic⟩ := exists_scaling rank hy hw
  obtain ⟨C₀, bridges⟩ := eventually_bridges.exists
  have A1 : (1 : ℝ) ≤ A := mod_cast A0
  have hC : 960 * (A : ℝ) ≤ (A * C₀ + 1 + 960 * A : ℕ) := mod_cast Nat.le_add_left _ _
  refine ⟨A * C₀ + 1 + 960 * A, ?_⟩
  filter_upwards [analytic, tendsto_natCast_atTop_atTop.eventually_ge_atTop (A : ℝ)]
    with k analytic large J x n a c 𝒱 normal sub n1 a0 le band mass
  have hq : 1 < q := band.prime.one_lt
  have k0 : (0 : ℝ) < k := by linarith
  have q0 : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (mod_cast band.prime.pos) n
  obtain ⟨c0, d₁, d₂, d₃⟩ := depths_step (m := A * C₀) (C := A * C₀ + 1 + 960 * A) A1 large (Nat.le_add_right _ _) a0 q0 le
  rw [← one_div_pow_pow] at d₂
  have t0 : 0 < a / (k : ℝ) ^ (A * C₀ + 1 + 960 * A) := by positivity
  have bridge := bridges (T := T.toSites) (𝒱 := 𝒱) ⟨band.measurableSet, band.real_pos⟩ (mul_pos (one_pos.trans_le A1) t0) d₁ analytic.1
    (isMove_step rank normal sub hq n1 (by positivity) c0 d₂ d₃ mass)
  filter_upwards [bridge, (tendsto_atTop_add_const_right atTop (n * log q) tendsto_id).eventually
    (eventually_near analytic.2)] with l bridge close u
  obtain ⟨w', close⟩ := close 1
  have e (s : ℝ) : exp l * (A * s) = A * (exp l * s) := by ring
  obtain ⟨j, hj, j', hj', h⟩ := pair_le_scaled band A0 (mul_pos (exp_pos l) (a0.trans_le le)) (mul_pos (exp_pos l) t0)
    (e _) (e _) hC (fun j => y k (⟨l, j⟩ * ⟨n * log q, 1⟩)) (fun j => y k (⟨l, j⟩ * ⟨0, x⟩))
    (w k ⟨l + n * log q, 1⟩) bridge close u
  have e₁ : ((⟨l, j⟩ : Pt K) * ⟨n * log q, 1⟩) = ⟨l + n * log q, j⟩ := Pt.ext rfl (mul_one j)
  have e₂ : ((⟨l, j'⟩ : Pt K) * ⟨0, x⟩) = ⟨l, j' * x⟩ := Pt.ext (add_zero l) rfl
  refine ⟨j, hj, j', hj', ?_⟩
  rw [← e₁, ← e₂]
  exact h

end GlobalDeRham
