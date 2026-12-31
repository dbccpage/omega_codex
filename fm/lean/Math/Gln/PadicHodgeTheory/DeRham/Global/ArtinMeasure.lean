import Gln.PadicHodgeTheory.DeRham.Global.TeichmullerGraphs
import Gln.PadicHodgeTheory.DeRham.Global.CyclotomicLevels
import Gln.PadicHodgeTheory.DeRham.Global.MaximumPrinciple
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Frequencies

noncomputable section

open MeasureTheory NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt
open Real (exp log)

namespace GlobalDeRham

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] [Registers G] (T : Tower K Ω G)

namespace Mass

theorem smul_eq_of_mem {n : ℕ} {γ : Gal(Ω/ℚ)} (h : γ ∈ cycLevel Ω ℓ n) {z : 𝓞 Ω} (hz : z ^ ℓ ^ n = 1) : γ • z = z := by
  have one : PadicInt.toZModPow n (cyclo ℓ γ : ℤ_[ℓ]) = 1 := h
  have hz' : (z : Ω) ^ ℓ ^ n = 1 := by simpa using congrArg (algebraMap (𝓞 Ω) Ω) hz
  have := cyclo_spec γ hz'
  rw [one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz', pow_one] at this
  exact RingOfIntegers.ext this

theorem cycLevel_anti {n m : ℕ} {γ : Gal(Ω/ℚ)} (h : γ ∈ cycLevel Ω ℓ (n + m)) : γ ∈ cycLevel Ω ℓ n :=
  mem_cycLevel.2 ((mem_cycLevel.1 h).trans (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (one_lt_ell (ℓ := ℓ)).le) (Nat.le_add_right ..)))

omit [IsAlgClosed Ω] [Registers G] in
theorem measurableSet_coset (N : Level Ω) (x : K) : MeasurableSet {φ : Pt K | T.gal (φ.sheet * x) ∈ N} :=
  (N.isOpen.preimage (T.continuous_gal.comp (f := fun φ : Pt K => φ.sheet * x)
    (TowerGroup.continuous_sheet.mul continuous_const))).measurableSet

theorem measurableSet_u (c : ℝ) : MeasurableSet {φ : Pt K | φ.u = c} :=
  (isClosed_eq TowerGroup.continuous_u continuous_const).measurableSet

omit [Registers G] in
theorem exists_band_measure_le {ι : Type} [Finite ι] {A : ι → Set T.Place} (meas : ∀ i, MeasurableSet (A i))
    (cover : ∀ᵐ v, T.prime v = ℓ → ∃ i, v ∈ A i) (n : ℕ) {p : ℕ} (pos : 0 < p) {c : ℝ}
    (bad : ¬∀ᵐ v, T.prime v = ℓ → ENNReal.ofReal c <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ p}) :
    ∃ (𝒱 : Set T.Place) (x : K), T.IsBand ℓ 𝒱 ∧ (∃ i, 𝒱 ⊆ A i) ∧ ∀ v ∈ 𝒱, IsPrimeKernel ℓ (T.kernel v) ∧
      .ofReal ((ℓ : ℝ)⁻¹ ^ n) ≤ T.kernel v {φ | φ.u = p * log ℓ ∧ T.gal (φ.sheet * x) ∈ cycLevel Ω ℓ n} ∧
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ p} ≤ .ofReal c := by
  have hℓ : ℓ.Prime := Fact.out
  let J : Subgroup K := (cycLevel Ω ℓ n).toSubgroup.comap T.gal
  have index : J.index = (cycLevel Ω ℓ n).toSubgroup.index := Subgroup.index_comap_of_surjective _ T.surjective_gal
  have ne : J.index ≠ 0 := by
    rw [index, ← Level.finrank_eq]
    exact Module.finrank_pos.ne'
  have : J.FiniteIndex := ⟨ne⟩
  have level (N : Level Ω) : MeasurableSet {φ : Pt K | T.gal φ.sheet ∈ N} := by
    simpa only [mul_one] using measurableSet_coset T N 1
  have set : MeasurableSet {φ : Pt K | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ p} :=
    (measurableSet_u 0).inter ((level _).inter (level _).compl)
  have set' (x : K) : MeasurableSet {φ : Pt K | φ.u = p * log ℓ ∧ T.gal (φ.sheet * x) ∈ cycLevel Ω ℓ n} :=
    (measurableSet_u _).inter (measurableSet_coset T _ x)
  obtain ⟨i, 𝒱, m, ne', h⟩ := exists_part (μ := volume) (ι := ι × (K ⧸ J)) (Q := fun v => IsPrimeKernel ℓ (T.kernel v))
    (D := {v | T.prime v = ℓ} ∩ {v | T.kernel v
      {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ p} ≤ .ofReal c})
    (B := fun i => A i.1 ∩ {v | .ofReal ((ℓ : ℝ)⁻¹ ^ n) ≤
      T.kernel v {φ | φ.u = p * log ℓ ∧ T.gal (φ.sheet * i.2.out) ∈ cycLevel Ω ℓ n}})
    ((T.isBand_over hℓ).measurableSet.inter (measurableSet_le (T.measurable_kernel_apply set) measurable_const))
    (fun i => (meas _).inter (measurableSet_le measurable_const (T.measurable_kernel_apply (set' _))))
    (fun zero => bad ((measure_eq_zero_iff_ae_notMem.1 zero).mono fun v hv above => not_le.1 fun le => hv ⟨above, le⟩)) (by
      filter_upwards [cover, T.ae_isPrimeKernel hℓ] with v h₁ h₂ hv
      obtain ⟨i, hi⟩ := h₁ hv.1
      obtain ⟨x, hx⟩ := exists_coset (κ := T.kernel v) (fun φ : Pt K => φ.sheet) (D := fun φ => φ.u = p * log ℓ)
        ((h₂ hv.1).measure_ofDegree pos) J ne (index_mul_le hℓ.pos (index.trans_le (index_cycLevel n)))
      exact ⟨h₂ hv.1, (i, x), hi, hx⟩)
  exact ⟨𝒱, i.2.out, ⟨hℓ, m, fun v hv => (h v hv).1.1, ne'⟩, ⟨i.1, fun v hv => (h v hv).2.1.1⟩,
    fun v hv => ⟨(h v hv).2.2, (h v hv).2.1.2, (h v hv).1.2⟩⟩

theorem exists_level {M : Window.Models} (windows : Window.HasWindows G T.places M) (e : Ω →+* PadicAlgCl ℓ) (k : ℕ) {n : ℕ}
    (pos : 1 ≤ n) {c : ℝ} (bad : ¬∀ᵐ v, T.prime v = ℓ → ENNReal.ofReal c <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ (n + 2 * k)}) :
    ∃ (N₁ : Level Ω) (W : ℝ → Stacks (Fin k → 𝓞 N₁.Fixed) (ℓ ^ k) G.points) (θ : 𝓞 N₁.Fixed →+* PadicAlgClosureIntegers₄ ℓ)
      (z : Gal(Ω/ℚ) → 𝓞 N₁.Fixed) (s : 𝓞 N₁.Fixed) (𝒱 : Set T.Place) (x : K),
      (∀ B : ℝ, 2 ^ 20 * ((Fintype.card Unit + Fintype.card (Fin 2)) * k * ℓ + 1) ≤ B →
        T.IsRegular (T.gauge (cycLevel Ω ℓ (n + 2 * k)) 1) 1 B fun φ =>
          Registers.Point.filt (graph (W φ.u) (z (T.gal φ.sheet) - 1))) ∧
      T.IsBand ℓ 𝒱 ∧ (∀ v ∈ 𝒱, IsPrimeKernel ℓ (T.kernel v) ∧
        .ofReal ((ℓ : ℝ)⁻¹ ^ n) ≤ T.kernel v {φ | φ.u = (n + 2 * k : ℕ) * log ℓ ∧ T.gal (φ.sheet * x) ∈ cycLevel Ω ℓ n} ∧
        T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ (n + 2 * k)} ≤ .ofReal c) ∧
      OnBand W (fun δ => G.pairingAt (δ • T.depth 𝒱)) θ ∧ (∀ γ, z γ ^ ℓ ^ (n + 2 * k) = 1) ∧
      (∀ γ ∈ cycLevel Ω ℓ n, ∀ γ' ∈ cycLevel Ω ℓ n, z γ ^ ℓ ^ (2 * k) = z γ' ^ ℓ ^ (2 * k)) ∧
      s ^ ℓ ^ (n + 2 * k - 1) = ℓ ∧ ∀ γ, z γ - 1 ∣ s := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨ζ, σ, hζ, hσ⟩ := exists_roots Ω hℓ.pos (n + 2 * k - 1)
  have one : ζ ^ ℓ ^ (n + 2 * k) = 1 := by
    have := hζ.pow_eq_one
    rwa [show n + 2 * k - 1 + 1 = n + 2 * k by omega] at this
  obtain ⟨N₁, W, ι, _, A, le, regular, meas, cover, h⟩ := exists_bands T windows e k (cycLevel Ω ℓ (n + 2 * k))
    Set.finite_empty (Set.finite_singleton σ)
  obtain ⟨𝒱, x, band, sub, mass⟩ := exists_band_measure_le T meas cover n (show 0 < n + 2 * k by omega) bad
  obtain ⟨τ, -, laws, -, roots⟩ := h 𝒱 band sub
  obtain ⟨s, hs⟩ := roots σ rfl
  have fixed (ν) (mem : ν ∈ cycLevel Ω ℓ (n + 2 * k)) : ν • ζ = ζ := smul_eq_of_mem mem one
  have fixed' (ν) (mem : ν ∈ cycLevel Ω ℓ (n + 2 * k)) : ν • (ζ - 1) = ζ - 1 := by rw [smul_sub, fixed ν mem, smul_one]
  choose z hz using fun γ : Gal(Ω/ℚ) => (mem_range_integers (N := N₁)).2 (smul_fixed (fun ν mem => fixed ν (le mem)) γ)
  have inj : Injective (algebraMap (𝓞 N₁.Fixed) (𝓞 Ω)) := RingOfIntegers.algebraMap.injective _ Ω
  have inj' : Injective (ringOfIntegersToZbar (turned N₁.Fixed e τ)) := fun _ _ eq =>
    RingOfIntegers.ext ((turned N₁.Fixed e τ).injective (congrArg Subtype.val eq))
  have root : s ^ ℓ ^ (n + 2 * k - 1) = ℓ := inj' (by rw [map_pow, hs, ← map_pow, hσ, map_natCast, map_natCast])
  have row (γ : Gal(Ω/ℚ)) := graphRow_descend (ℓ := ℓ) (N := N₁) k (fun ν mem => fixed' ν (le mem)) γ (z := z γ - 1)
    (by rw [map_sub, map_one, hz, smul_sub, smul_one])
  have prim (γ : Gal(Ω/ℚ)) : IsPrimitiveRoot (z γ) (ℓ ^ (n + 2 * k - 1 + 1)) := by
    refine IsPrimitiveRoot.of_map_of_injective ?_ inj
    rw [hz]
    exact hζ.map_of_injective (f := MulSemiringAction.toRingHom Gal(Ω/ℚ) (𝓞 Ω) γ) (MulAction.injective γ)
  have low (γ) (mem : γ ∈ cycLevel Ω ℓ n) : (γ • ζ) ^ ℓ ^ (2 * k) = ζ ^ ℓ ^ (2 * k) := by
    rw [← smul_pow']
    exact smul_eq_of_mem mem (by rw [← pow_mul, ← pow_add, add_comm, one])
  refine ⟨N₁, W, _, z, s, 𝒱, x, fun B large => ?_, band, mass, laws, fun γ => inj ?_, fun γ mem γ' mem' => inj ?_, root, fun γ => ?_⟩
  · have := regular Unit (Fin 2) (graphRow (WittVector.teichmuller ℓ (ζ - 1))) _ B le_rfl
      (fun ν mem => graphRow_fixed (fixed' ν mem)) (fun γ => by rw [row]; exact freeRows_graphRow _) large
    simpa only [row] using this
  · rw [map_pow, hz, ← smul_pow', one, smul_one, map_one]
  · rw [map_pow, map_pow, hz, hz, low γ mem, low γ' mem']
  · exact (IsIntegrallyClosed.pow_dvd_pow_iff (pow_ne_zero (n + 2 * k - 1) hℓ.ne_zero)).1
      ((FontaineMazurTheory.Witt.sub_one_pow_dvd (prim γ)).trans (dvd_of_eq root.symm))

end Mass

theorem exists_mass (rank : T.rank = 0) {M : Window.Models} (windows : Window.HasWindows G T.places M)
    (e : Ω →+* PadicAlgCl ℓ) : ∃ m₀ : ℕ, ∀ n, 1 ≤ n → ∀ᵐ v, T.prime v = ℓ → ENNReal.ofReal ((ℓ : ℝ)⁻¹ ^ m₀) <
      T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ cycLevel Ω ℓ n ∧ T.gal φ.sheet ∉ cycLevel Ω ℓ (n + m₀)} := by
  have hℓ : ℓ.Prime := Fact.out
  by_contra none
  choose n hn using fun k => Classical.not_forall.1 (not_exists.1 none (2 * k))
  have pos (k) := (Classical.not_imp.1 (hn k)).1
  have bad (k) := (Classical.not_imp.1 (hn k)).2
  choose N₁ W θ z s 𝒱 x regular band mass laws one near root dvd using fun k => Mass.exists_level T windows e k (pos k) (bad k)
  have family : T.IsRegularFamily (fun k => cycLevel Ω ℓ (n k + 2 * k)) 1 fun k φ =>
      Mass.graph (W k φ.u) (z k (T.gal φ.sheet) - 1) := ⟨1, 2, (Mass.eventually_bound ℓ).mono fun k => regular k _⟩
  obtain ⟨C, hC⟩ := frobenius_step (q := ℓ) rank family family
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (hC.and ((eventually_ge_atTop 1).and (Mass.eventually_big hℓ.one_lt C)))
  replace hk (i : ℕ) := hk (i + k₀) (Nat.le_add_left ..)
  have l0 : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ.pos
  choose l hl using fun i => ((hk i).1 ((cycLevel Ω ℓ (n (i + k₀))).toSubgroup.comap T.gal) (x _) (n (i + k₀) + 2 * (i + k₀))
    ((ℓ : ℝ)⁻¹ ^ n (i + k₀)) ((ℓ : ℝ)⁻¹ ^ (2 * (i + k₀))) (𝒱 _) inferInstance (fun _ => Mass.cycLevel_anti)
    ((pos _).trans (Nat.le_add_right ..)) (by positivity) (Mass.mass_le hℓ.pos) (band _) (mass (i + k₀))).exists
  choose j hj j' _ step using fun i => hl i (Mass.test ℓ G.points (i + k₀))
  exact Mass.no_step (P := fun _ => G.points) (k := fun i => i + k₀) (n := fun i => n (i + k₀))
    (O := fun i => 𝓞 (N₁ (i + k₀)).Fixed) (W := fun i => W (i + k₀)) (θ := fun i => θ (i + k₀))
    (β := fun i δ => G.pairingAt (δ • T.depth (𝒱 (i + k₀)))) (l := l) (z₁ := fun i => z _ (T.gal (j i)))
    (z₂ := fun i => z _ (T.gal 1)) (z₃ := fun i => z _ (T.gal (j' i * x (i + k₀)))) (s := fun i => s _)
    (fun i => laws _) (tendsto_add_atTop_nat k₀) (fun i => (hk i).2.1) (fun i => (hk i).2.2) (fun i => one ..) (fun i => one ..)
    (fun i => one ..) (fun i => near _ _ (hj i) _ (by rw [map_one]; exact one_mem _)) (fun i => root _) (fun i => dvd ..) step

end GlobalDeRham
