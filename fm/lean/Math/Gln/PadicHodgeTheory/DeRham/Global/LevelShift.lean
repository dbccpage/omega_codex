import Gln.PadicHodgeTheory.DeRham.Global.ArtinMeasure
import Gln.PadicHodgeTheory.DeRham.Global.BandAndFrequency
import Gln.PadicHodgeTheory.DeRham.Global.CellsOfPlaces

noncomputable section

open MeasureTheory NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt
open Real (exp log)

namespace GlobalDeRham

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] [Registers G] (T : Tower K Ω G)

theorem cycLevel_anti {a b : ℕ} (le : a ≤ b) : (cycLevel Ω ℓ b).toSubgroup ≤ (cycLevel Ω ℓ a).toSubgroup := by
  intro γ h
  have one : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (Fact.out : ℓ.Prime).one_lt.le
  have h' : γ ∈ cycLevel Ω ℓ b := h
  have h'' : γ ∈ cycLevel Ω ℓ a :=
    mem_cycLevel.2 ((mem_cycLevel.1 h').trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ one) le))
  exact h''

omit [IsAlgClosed Ω] [Registers G] in
theorem measurableSet_coset (J : Level Ω) (x : K) :
    MeasurableSet {φ : Pt K | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J.toSubgroup.comap T.gal} := by
  have h₁ : IsClosed {φ : Pt K | φ.u = 0} := isClosed_eq TowerGroup.continuous_u continuous_const
  have c : Continuous fun φ : Pt K => T.gal (x⁻¹ * φ.sheet) :=
    T.continuous_gal.comp (continuous_const.mul TowerGroup.continuous_sheet)
  have h₂ : IsOpen {φ : Pt K | x⁻¹ * φ.sheet ∈ J.toSubgroup.comap T.gal} := J.isOpen.preimage c
  exact h₁.measurableSet.inter h₂.measurableSet

omit [Registers G] in
theorem exists_cells {m₀ n i k C : ℕ} {N : Level Ω} (hn : 1 ≤ n) (hi : m₀ ≤ i) (hk : 1 ≤ k)
    (mass : ∀ᵐ v, T.prime v = ℓ → ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀) <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ (n + m₀)})
    (int : ∫⁻ v in {v | T.prime v = ℓ}, T.kernel v (T.nontrivialOnLevelPoints N) ≤ .ofReal (k ^ C)) :
    ∃ (t : Finset K) (A : K → Set T.Place), (∀ x, MeasurableSet (A x)) ∧
      volume {v | T.prime v = ℓ ∧ ∀ x : t, v ∉ A x} ≤ ENNReal.ofReal (k : ℝ)⁻¹ ∧
      (∀ x ∈ t, T.gal x ∈ cycLevel Ω ℓ n ∧ T.gal x ∉ cycLevel Ω ℓ (n + m₀)) ∧
      ∀ x, ∀ v ∈ A x, IsPrimeKernel ℓ (T.kernel v) ∧ ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀ / ℓ ^ i) ≤
        T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ (cycLevel Ω ℓ (n + i)).toSubgroup.comap T.gal} ∧
        T.kernel v (T.nontrivialOnLevelPoints N) ≤ ENNReal.ofReal (k * k ^ C) := by
  have hℓ : ℓ.Prime := Fact.out
  have ℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ.pos
  have kpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have fin := Move.finiteIndex_level (cycLevel Ω ℓ (n + i))
  have idx : (((cycLevel Ω ℓ (n + i)).toSubgroup.relIndex (cycLevel Ω ℓ n).toSubgroup : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ i := by
    exact_mod_cast relIndex_cycLevel (Ω := Ω) (ℓ := ℓ) hn i
  have good : ∀ᵐ v, T.prime v = ℓ → IsPrimeKernel ℓ (T.kernel v) ∧ ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀) <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ (cycLevel Ω ℓ n).toSubgroup ∧
        T.gal φ.sheet ∉ (cycLevel Ω ℓ (n + m₀)).toSubgroup} := by
    filter_upwards [T.ae_isPrimeKernel hℓ, mass] with v h₁ h₂ e
    exact ⟨h₁ e, h₂ e⟩
  exact Move.exists_cells volume T.gal T.surjective_gal T.kernel T.measurable_kernel (fun φ : Pt K => φ.u = 0)
    (fun φ : Pt K => φ.sheet) (cycLevel Ω ℓ n).toSubgroup (cycLevel Ω ℓ (n + m₀)).toSubgroup
    (cycLevel Ω ℓ (n + i)).toSubgroup (cycLevel_anti (Nat.add_le_add_left hi n)) (pow_pos ℓpos i) idx
    (measurableSet_coset T _) (fun v => T.prime v = ℓ) (T.toSites.isBand_over hℓ).measurableSet
    (fun v => IsPrimeKernel ℓ (T.kernel v)) (pow_nonneg (inv_nonneg.2 ℓpos.le) m₀) good
    (fun v => T.kernel v (T.nontrivialOnLevelPoints N)) (T.measurable_nontrivialOnLevelPoints N) (pow_pos kpos C) kpos int

omit [Registers G] in
theorem exists_cells_family {m₀ : ℕ} {n i : ℕ → ℕ} {N : ℕ → Level Ω} (mild : T.IsMild ℓ N)
    (hn : ∀ᶠ k in atTop, 1 ≤ n k ∧ m₀ ≤ i k)
    (mass : ∀ n, 1 ≤ n → ∀ᵐ v, T.prime v = ℓ → ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀) <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ (n + m₀)}) :
    ∃ (C : ℕ) (t : ℕ → Finset K) (A : ℕ → K → Set T.Place), (∀ k x, MeasurableSet (A k x)) ∧ ∀ᶠ k : ℕ in atTop,
      volume {v | T.prime v = ℓ ∧ ∀ x : t k, v ∉ A k x} ≤ volume {v | T.prime v = ℓ} / 2 ∧
      (∀ x ∈ t k, T.gal x ∈ cycLevel Ω ℓ (n k) ∧ T.gal x ∉ cycLevel Ω ℓ (n k + m₀)) ∧
      ∀ x, ∀ v ∈ A k x, IsPrimeKernel ℓ (T.kernel v) ∧ ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀ / ℓ ^ i k) ≤
        T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ (cycLevel Ω ℓ (n k + i k)).toSubgroup.comap T.gal} ∧
        T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ ENNReal.ofReal (k * k ^ C) := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨C, hC⟩ := mild
  have ex : ∀ᶠ k : ℕ in atTop, ∃ d : Finset K × (K → {A : Set T.Place // MeasurableSet A}),
      volume {v | T.prime v = ℓ ∧ ∀ x : d.1, v ∉ (d.2 x).1} ≤ volume {v | T.prime v = ℓ} / 2 ∧
      (∀ x ∈ d.1, T.gal x ∈ cycLevel Ω ℓ (n k) ∧ T.gal x ∉ cycLevel Ω ℓ (n k + m₀)) ∧
      ∀ x, ∀ v ∈ (d.2 x).1, IsPrimeKernel ℓ (T.kernel v) ∧ ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀ / ℓ ^ i k) ≤
        T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ (cycLevel Ω ℓ (n k + i k)).toSubgroup.comap T.gal} ∧
        T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ ENNReal.ofReal (k * k ^ C) := by
    filter_upwards [hC, hn, eventually_ge_atTop 1, Move.inv_le_half hℓ] with k int hn hk half
    obtain ⟨t, A, meas, small, mem, prop⟩ := exists_cells T hn.1 hn.2 hk (mass _ hn.1) int
    refine ⟨(t, fun x => ⟨A x, meas x⟩), ?_, mem, prop⟩
    rw [T.volume_prime hℓ]
    exact small.trans half
  obtain ⟨d, hd⟩ := ex.choice
  exact ⟨C, fun k => (d k).1, fun k x => ((d k).2 x).1, fun k x => ((d k).2 x).2, hd⟩

theorem exists_move (rank : T.rank = 0) {M : Window.Models} (windows : Window.HasWindows G T.places M)
    (e : Ω →+* PadicAlgCl ℓ) : ∃ m₀ : ℕ, ∀ (V W : ℕ → Type) [∀ k, Finite (V k)] [∀ k, Nonempty (V k)]
      [∀ k, Finite (W k)] [∀ k, Nonempty (W k)] (N N' : ℕ → Level Ω) (y : ∀ k, Pt K → G.points.Point (V k))
      (w : ∀ k, Pt K → G.points.Point (W k)) (n i : ℕ → ℕ) (Q : Situation T.toSites ℓ → Prop), T.IsMild ℓ N →
      T.IsRegularFamily N 1 y → T.IsRegularFamily N' 1 w →
      (∀ᶠ k in atTop, 1 ≤ n k ∧ m₀ ≤ i k ∧ N k ≤ cycLevel Ω ℓ (n k + i k)) → (∀ᶠ s in T.generic ℓ, Q s) →
      ∃ (s : Situation T.toSites ℓ) (C : ℕ), Q s ∧ ∀ᶠ k : ℕ in atTop, exp (s.u k) ≤ k ^ C * s.δ k ∧
        ∀ (γ : K) (u : G.points.Point (V k × W k)), ∃ j x : K, T.gal j ∈ cycLevel Ω ℓ (n k + i k) ∧
          T.gal x ∈ cycLevel Ω ℓ (n k) ∧ T.gal x ∉ cycLevel Ω ℓ (n k + m₀) ∧
          (G.pairingAt (exp (s.u k + i k * log ℓ - 1) • T.depth (s.band k))).pair u
            (G.points.sum (y k ⟨s.u k + i k * log ℓ, j⟩) (w k ⟨s.u k + i k * log ℓ, γ⟩)) ≤
          (s.pairing G k).pair u (G.points.sum (y k ⟨s.u k + i k * log ℓ, x⟩) (w k ⟨s.u k + i k * log ℓ, γ⟩)) +
            C * ‖u‖ := by
  have hℓ : ℓ.Prime := Fact.out
  have ℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ.pos
  obtain ⟨m₀, mass⟩ := exists_mass T rank windows e
  refine ⟨m₀, fun V W _ _ _ _ N N' y w n i Q mild hy hw hn gen => ?_⟩
  obtain ⟨C', t, A, meas, cells⟩ := exists_cells_family T mild (hn.mono fun k h => ⟨h.1, h.2.1⟩) mass
  obtain ⟨C, hC⟩ := one_frequency (q := ℓ) rank hy hw
  obtain ⟨θ, hrange, hθ⟩ := Move.exists_ratio (D := C' + C + 2) (by omega)
  let P : ∀ k, ↥(t k) → Set T.Place → ℝ → Prop := fun k _ 𝒱 l =>
    ∀ (γ : K) (u : G.points.Point (V k × W k)), ∃ j x : K, T.gal j ∈ cycLevel Ω ℓ (n k + i k) ∧
      T.gal x ∈ cycLevel Ω ℓ (n k) ∧ T.gal x ∉ cycLevel Ω ℓ (n k + m₀) ∧
      (G.pairingAt (exp (l + i k * log ℓ - 1) • T.depth 𝒱)).pair u
        (G.points.sum (y k ⟨l + i k * log ℓ, j⟩) (w k ⟨l + i k * log ℓ, γ⟩)) ≤
      (G.pairingAt ((exp l * θ k) • T.depth 𝒱)).pair u
        (G.points.sum (y k ⟨l + i k * log ℓ, x⟩) (w k ⟨l + i k * log ℓ, γ⟩)) + C * ‖u‖
  have hP : ∀ᶠ k in atTop, ∀ (x : ↥(t k)) (𝒱 : Set T.Place), T.toSites.IsBand ℓ 𝒱 → 𝒱 ⊆ A k x →
      ∀ᶠ l in atTop, P k x 𝒱 l := by
    filter_upwards [cells, hC, hθ, hn, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((ℓ : ℝ) ^ m₀),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k cell hC hθ hn big one x 𝒱 band sub
    obtain ⟨-, mem, prop⟩ := cell
    obtain ⟨xA, xB⟩ := mem x x.2
    have JB : (cycLevel Ω ℓ (n k + i k)).toSubgroup ≤ (cycLevel Ω ℓ (n k + m₀)).toSubgroup :=
      cycLevel_anti (Nat.add_le_add_left hn.2.1 _)
    have JA : (cycLevel Ω ℓ (n k + i k)).toSubgroup ≤ (cycLevel Ω ℓ (n k)).toSubgroup :=
      cycLevel_anti (Nat.le_add_right _ _)
    have θpos : 0 < θ k := (Real.exp_pos _).trans_le (hrange k).1
    have h₁ : ∀ κ, T.gal κ ∈ N k → κ ∈ (cycLevel Ω ℓ (n k + i k)).toSubgroup.comap T.gal := fun κ h => hn.2.2 h
    have h₂ : x.1 ∉ (cycLevel Ω ℓ (n k + i k)).toSubgroup.comap T.gal := fun h => xB (JB h)
    have h₃ : (1 : ℝ) ≤ k * k ^ C' := one_le_mul_of_one_le_of_one_le one (one_le_pow₀ one)
    have h₄ : θ k / ℓ ^ i k ≤ (ℓ : ℝ)⁻¹ ^ m₀ / ℓ ^ i k / (k * k ^ C' * k ^ C) := by
      rw [hθ]
      exact Move.depth_le ℓpos m₀ (i k) C C' big
    have main := hC _ x.1 _ _ _ 𝒱 h₁ h₂ h₃ band (fun v hv => prop x.1 v (sub hv)) (div_pos θpos (pow_pos ℓpos _)) h₄
    filter_upwards [(tendsto_atTop_add_const_right atTop (i k * log ℓ) tendsto_id).eventually main] with l hl γ u
    obtain ⟨j, hj, j', hj', le⟩ := hl γ u
    have mA : T.gal x.1 * T.gal j' ∈ (cycLevel Ω ℓ (n k)).toSubgroup := Subgroup.mul_mem _ xA (JA hj')
    have mB : T.gal x.1 * T.gal j' ∉ (cycLevel Ω ℓ (n k + m₀)).toSubgroup := fun h =>
      xB ((Subgroup.mul_mem_cancel_right _ (JB hj')).1 h)
    rw [← map_mul] at mA mB
    simp only [id] at le
    rw [Move.exp_shift ℓpos] at le
    exact ⟨j, x.1 * j', hj, mA, mB, le⟩
  obtain ⟨s, hs, hδ, good⟩ := exists_situation hℓ gen (ι := fun k => ↥(t k)) (fun k x => A k x.1)
    (fun k x => meas k x.1) (cells.mono fun k h => h.1) P hP θ hrange
  refine ⟨s, C' + C + 2, hs, ?_⟩
  filter_upwards [good, hθ, tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with k good hθ kpos
  obtain ⟨_, good⟩ := good
  refine ⟨?_, fun γ u => ?_⟩
  · rw [hδ, hθ, mul_left_comm, mul_inv_cancel₀ (pow_pos kpos _).ne', mul_one]
  · obtain ⟨j, x, hj, hA, hB, le⟩ := good γ u
    refine ⟨j, x, hj, hA, hB, le.trans (add_le_add (le_of_eq ?_) ?_)⟩
    · change _ = (G.pairingAt (s.δ k • T.depth (s.band k))).pair _ _
      rw [hδ k]
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (EuclideanCone.norm_nonneg u)

end GlobalDeRham
