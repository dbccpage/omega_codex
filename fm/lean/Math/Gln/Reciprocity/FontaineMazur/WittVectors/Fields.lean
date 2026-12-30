import Gln.Reciprocity.FontaineMazur.WittVectors.Families
import Gln.Reciprocity.FontaineMazur.WittVectors.ExactContact
import Gln.Reciprocity.FontaineMazur.WittVectors.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.Transport.Hypotheses

noncomputable section

open NumberField Function FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine
open scoped NNReal Matrix

namespace FontaineMazurTheory.Witt

open Filter MeasureTheory IsDedekindDomain FontaineMazurTheory.Character

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ) {k d : ℕ} {N : Level Ω}

local instance nonempty_level : Nonempty (Level Ω) := ⟨⟨⊤, Subgroup.normal_top⟩⟩

theorem eventually_fixes (x : Ω) : ∀ᶠ N : Level Ω in atBot, ∀ γ ∈ N, γ x = x := by
  obtain ⟨N, -, h⟩ := eventually_narrow (stabilizer_isOpen_of_isIntegral x) le_rfl
  exact (eventually_le_atBot N).mono fun _ le γ mem => h γ (le mem)

theorem eventually_exists_eq (a : 𝓞 Ω) : ∀ᶠ N : Level Ω in atBot, ∀ τ, ∃ b, ringOfIntegersToZbar (turned N.Fixed e τ) b = ringOfIntegersToZbar e a :=
  (eventually_fixes (a : Ω)).mono fun _ h τ => (mem_range_integers.2 (smul_fixed (a := a) (fun γ mem => RingOfIntegers.ext (h γ mem)) τ⁻¹)).imp
    fun _ eq => congrArg (ringOfIntegersToZbar e) (eq_inv_smul_iff.1 eq)

variable (N) in
def descend (b : WittVector ℓ (𝓞 Ω)) : WittVector ℓ (𝓞 N.Fixed) := .mk ℓ fun i => invFun (algebraMap _ _) (b.coeff i)

theorem map_descend {b : WittVector ℓ (𝓞 Ω)} (fixed : ∀ ν ∈ N, conj ν b = b) (γ : Gal(Ω/ℚ)) :
    WittVector.map (algebraMap _ _) (descend N (conj γ b)) = conj γ b :=
  WittVector.ext fun i => invFun_eq (mem_range_integers.2 (smul_fixed (fun ν mem => congrArg (·.coeff i) (fixed ν mem)) γ))

theorem turned_descend {b : WittVector ℓ (𝓞 Ω)} (fixed : ∀ ν ∈ N, conj ν b = b) (τ γ : Gal(Ω/ℚ)) :
    WittVector.map (ringOfIntegersToZbar (turned N.Fixed e τ)) (descend N (conj γ b)) = WittVector.map (ringOfIntegersToZbar e) (conj (τ * γ) b) := by
  conv_rhs => rw [conj_mul, ← map_descend fixed]
  rfl

theorem entries_descend {b : WittVector ℓ (𝓞 Ω)} (fixed : ∀ ν ∈ N, conj ν b = b) (γ : Gal(Ω/ℚ)) (j : Fin k) :
    algebraMap _ (𝓞 Ω) (entries k (descend N (conj γ b)) j) = γ • entries k b j := by
  simpa [entries_map] using congrArg (entries k · j) (map_descend fixed γ)

variable [IsAlgClosed Ω]

theorem eventually_exists_modEq (k : ℕ) (X : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) :
    ∀ᶠ N : Level Ω in atBot, ∀ τ, ∃ b, WittVector.map (ringOfIntegersToZbar (turned N.Fixed e τ)) b ≡ X [SMOD half ℓ k] := by
  choose a near _ using fun i => exists_ringOfIntegersToZbar_near e (X.coeff i)
  filter_upwards [(Set.finite_Iio k).eventually_all.2 fun i _ => eventually_exists_eq e (a i)] with N h τ
  choose! b eq using (h · · τ)
  exact ⟨.mk ℓ b, modEq_of_coeff (by norm_num) fun i hi => by simpa [eq i hi] using near i⟩

theorem eventually_mem_listed (k : ℕ) {x : Bmax ℓ} (small : IsSmall x) :
    ∀ᶠ N : Level Ω in atBot, ∀ τ, x ∈ listed k (ringOfIntegersToZbar (turned N.Fixed e τ)) := by
  obtain ⟨X, h⟩ := mem_listed_of_isSmall (k := k) small
  exact (eventually_exists_modEq e k _).mono fun _ ex τ => (ex τ).imp fun _ => h.of_modEq

theorem eventually_hasWitness : ∃ c, ∀ k, ∀ᶠ N : Level Ω in atBot, ∀ τ, HasWitness c k (ringOfIntegersToZbar (turned N.Fixed e τ)) := by
  refine (exists_witness e).imp fun c h k => ?_
  obtain ⟨s, ω, q, root, hω, hq, eq⟩ := h k (3 * width k + 2) _ (le_pow_width ℓ k)
  filter_upwards [eventually_exists_eq e s, eventually_exists_modEq e k ω, eventually_exists_modEq e k q,
    eventually_mem_listed e k isSmall_twoPiI] with N h₁ h₂ h₃ h₄ τ
  obtain ⟨s', hs⟩ := h₁ τ
  obtain ⟨ω', eω⟩ := h₂ τ
  obtain ⟨q', eq'⟩ := h₃ τ
  obtain ⟨T, hT⟩ := h₄ τ
  have inj : Injective (ringOfIntegersToZbar (turned N.Fixed e τ)) := fun _ _ eq => RingOfIntegers.ext ((turned N.Fixed e τ).injective (congrArg Subtype.val eq))
  refine ⟨s', ω', q', T, inj (by rw [map_pow, hs, ← map_pow, root, map_natCast, map_natCast]),
    SModEq.sub_mem.1 ((eω.mono half_le_inside).trans (SModEq.sub_mem.2 hω)), SModEq.zero.1 ((eq'.mono half_le_inside).trans (SModEq.zero.2 hq)), hT, ?_⟩
  simp only [map_mul, WittVector.map_teichmuller, hs]
  exact ((eq'.mul .rfl).trans (eq _ hT)).trans (.mul .rfl (.mul .rfl eω.symm))

variable (ℓ) in
theorem exists_level_hasRoots (k : ℕ) (N : Level Ω) : ∃ (N' : Level Ω) (σ : 𝓞 N.Fixed →+* 𝓞 N'.Fixed),
    (∀ a, algebraMap _ (𝓞 Ω) (σ a) = algebraMap _ _ a) ∧ HasRoots ℓ k σ ∧ HasRoots ℓ (k + 1) σ := by
  choose S hS using fun k => exists_finset_hasRoots ℓ k (algebraMap N.Fixed Ω)
  have all (k) := (S k).eventually_all.2 fun x _ => (eventually_fixes x).mono fun N => N.mem_range.2
  obtain ⟨N', le, h, h'⟩ := ((eventually_le_atBot N).and ((all k).and (all (k + 1)))).exists
  let f : N.Fixed →+* N'.Fixed := (IntermediateField.inclusion (IntermediateField.fixedField_le (show N'.toSubgroup ≤ N.toSubgroup from le))).toRingHom
  exact ⟨N', RingOfIntegers.mapRingHom f, fun _ => rfl, hS _ _ (algebraMap _ Ω) _ (fun _ => rfl) h, hS _ _ (algebraMap _ Ω) _ (fun _ => rfl) h'⟩

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) {F : Type} [Field F] [NumberField F]
  (V : FieldDepths T.places.primes F)

omit [IsAlgClosed Ω] in
variable (ℓ) in
theorem exists_sets : ∃ A : primeSupport (ℓ : 𝓞 F) → Set T.Place, (∀ 𝔓, MeasurableSet (A 𝔓)) ∧ (∀ᵐ v, T.prime v = ℓ → ∃ 𝔓, v ∈ A 𝔓) ∧
    ∀ 𝔓 B, T.IsBand ℓ B → B ⊆ A 𝔓 → T.depth B ≤ (𝔓.1.ord (ℓ : F) : ℝ) • V 𝔓 := by
  have ord (𝔓 : HeightOneSpectrum (𝓞 F)) : (0 : ℝ) ≤ 𝔓.ord (ℓ : F) := Int.cast_nonneg (𝔓.ord_algebraMap_nonneg ℓ)
  have nonneg (𝔓) := smul_nonneg (ord 𝔓) (V.nonneg 𝔓)
  have total := (V.sum_eq hℓ.out).trans ((congrArg (· ℓ) T.places_primes).trans (T.chart_prime hℓ.out).symm)
  have whole := (T.isBand_over hℓ.out).integrable
  have each (𝔓 : primeSupport (ℓ : 𝓞 F)) : ∃ g, Measurable g ∧ Integrable g ∧ T.chart g = (𝔓.1.ord (ℓ : F) : ℝ) • V 𝔓 := by
    obtain ⟨g, int, eq⟩ := T.solid whole (nonneg 𝔓) (total ▸ Finset.single_le_sum (fun 𝔓 _ => nonneg 𝔓) 𝔓.2)
    exact ⟨_, int.1.measurable_mk, int.congr int.1.ae_eq_mk, (T.chart.congr_ae int int.1.ae_eq_mk).symm.trans eq⟩
  choose g meas int eq using each
  have zero : T.chart 0 = 0 := by simp
  refine ⟨fun 𝔓 => {v | g 𝔓 v = 1}, fun 𝔓 => meas 𝔓 (measurableSet_singleton 1), ?_, fun 𝔓 B band sub => ?_⟩
  · have sum := (T.chart.eq_iff (integrable_finsetSum' .univ fun 𝔓 _ => int 𝔓) whole).1
      (by rw [T.chart.map_sum fun 𝔓 _ => int 𝔓, ← total, ← Finset.sum_coe_sort (primeSupport _)]; simp only [eq])
    have apart (𝔓 𝔔) : ∀ᵐ v, 𝔔 ≠ 𝔓 → min (g 𝔔 v) (g 𝔓 v) = 0 := eventually_imp_distrib_left.2 fun ne =>
      (T.chart.eq_iff ((int 𝔔).inf (int 𝔓)) (integrable_zero ..)).1 (by
        rw [T.chart.map_inf (int _) (int _), eq, eq, Depth.smul_inf_smul_eq_zero (V.disjoint (Subtype.coe_ne_coe.2 ne)) (ord _) (ord _), ← zero])
    filter_upwards [sum, ae_all_iff.2 fun 𝔓 => ae_all_iff.2 (apart 𝔓)] with v sum apart hv
    rw [Finset.sum_apply, Set.indicator_of_mem (by exact hv), Pi.one_apply] at sum
    obtain ⟨𝔓, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
    exact ⟨𝔓, (Fintype.sum_eq_single (f := (g · v)) 𝔓 fun 𝔔 h => by have := apart 𝔓 𝔔 h; grind).symm.trans sum⟩
  rw [← eq]
  refine T.chart.mono_ae band.integrable (int 𝔓) ?_
  filter_upwards [(T.chart.le_iff (integrable_zero ..) (int 𝔓)).1 (zero.trans_le (eq 𝔓 ▸ nonneg _))] with v hv
  exact Set.indicator_apply_le' (fun h => (sub h).out.ge) fun _ => hv

variable [Registers G] {V}

omit [IsAlgClosed Ω] in
theorem onBand {X : FiltrationCone F} (W : Window.ReceivesPaths X G V) {O : Type} [CommRing O] {σ : O →+* 𝓞 F} (inj : Injective σ)
    (roots : HasRoots ℓ k σ) (roots' : HasRoots ℓ (k + 1) σ) (j : F →+* PadicAlgCl ℓ) {B : Set T.Place} (band : T.IsBand ℓ B)
    (le : T.depth B ≤ ((Adic.prime j).ord (ℓ : F) : ℝ) • V (Adic.prime j)) :
    OnBand (stacksAt W inj ℓ k) (fun δ => G.pairingAt (δ • T.depth B)) ((ringOfIntegersToZbar j).comp σ) where
  anti {δ δ'} pos le _ _ _ y x := by
    have pos' := pos.trans_le le
    simpa only [smul_smul, div_mul_cancel₀ _ pos'.ne'] using
      pairingAt_le_smul (smul_depth_pos pos' band.depth_pos) (div_pos pos pos') (div_le_one_of_le₀ le pos'.le) y x
  atPlace {δ} pos := atPlace W inj roots roots' (𝔓 := Adic.prime j)
    ⟨one_pos, by simpa using ell_mem_openBall, fun a h ne => Int.cast_one_le_of_pos (ord_pos_of_norm_lt j (RingOfIntegers.coe_ne_zero_iff.2 ne) h)⟩
    (fun κ hκ => ⟨mul_pos hκ.1 (ord_ell_pos j), by simpa using ell_mem_ball hκ.2, fun a h ne => (ringOfIntegersToZbar_mem_ball j ne).1 h⟩)
    (smul_depth_pos pos band.depth_pos) (by rw [Real.exp_log pos, mul_smul]; exact smul_le_smul_of_nonneg_left le pos.le)
  loss_le root := by
    have whole := T.isBand_over hℓ.out
    have rest := whole.integrable.sub band.integrable
    refine loss_le root W inj band.depth_pos ((T.chart.map_inf band.integrable rest).symm.trans ((congrArg _ (a₂ := 0) (funext fun v => ?_)).trans (by simp)))
      ((T.chart.map_add band.integrable rest).symm.trans (by rw [add_sub_cancel, T.chart_prime hℓ.out, T.places_primes]))
    by_cases mem : v ∈ B
    · simp [mem, (band.subset mem).out]
    · simp [mem, Set.indicator_apply, ite_nonneg]

variable {ι κ n : Type} [Finite ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem exists_equations {models : Window.Models} (windows : Window.HasWindows G T.places models) {c : ℕ}
    (witness : ∀ᶠ N : Level Ω in atBot, ∀ τ, HasWitness c k (ringOfIntegersToZbar (turned N.Fixed e τ))) {ρ : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]}
    (cont : Continuous ρ) {w : ℕ} {Ψ : ι → κ → n → Bmax ℓ} (period : ∀ i b, Periods.IsPeriod (fun g => ρ (Periods.restrict e g)) w (Ψ i b))
    (small : ∀ i b a, IsSmall (Ψ i b a)) {S : Set (Bmax ℓ)} (finite : S.Finite) (hS : ∀ x ∈ S, IsSmall x) :
    ∃ (N N₁ N₂ : Level Ω) (W : ℝ → Stacks (Fin k → 𝓞 N₁.Fixed) (ℓ ^ k) G.points) (M : ι → Gal(Ω/ℚ) → Matrix n (κ ⊕ n) (Fin k → 𝓞 N₁.Fixed))
      (A : primeSupport (ℓ : 𝓞 N₂.Fixed) → Set T.Place), IsNarrow (degreeBound ℓ (Fintype.card n * Fintype.card n + 1) k) N ∧
      (∀ i (B : ℝ), 2 ^ 20 * ((Fintype.card n + Fintype.card (κ ⊕ n)) * k * ℓ + 1) ≤ B →
        T.IsRegular (T.gauge N 1) 1 B fun x => Registers.Point.filt ((W x.u).solutionGroupPoint (M i (T.gal x.sheet)))) ∧
      (∀ 𝔓, MeasurableSet (A 𝔓)) ∧ (∀ᵐ v, T.prime v = ℓ → ∃ 𝔓, v ∈ A 𝔓) ∧ ∀ B, T.IsBand ℓ B → (∃ 𝔓, B ⊆ A 𝔓) →
        ∃ τ θ, OnBand W (fun δ => G.pairingAt (δ • T.depth B)) θ ∧ HasWitness c k θ ∧ S ⊆ listed k θ ∧ (∀ i b a, Ψ i b a ∈ listed k θ) ∧
          ∀ i γ, Encodes θ w (Ψ i) (ρ (τ * γ)) (M i γ) := by
  obtain ⟨Q, ne, fQ, hQ⟩ := exists_represents_twoPiI e (Nat.le_add_left 1 (Fintype.card n * Fintype.card n)) k w
  choose Φ fΦ hΦ using fun i b => exists_represents_period (k := k) e cont (Nat.le_add_right _ 1)
    (fun a => mem_listed_of_isSmall (small i b a)) (period i b)
  obtain ⟨N, hN, fixed⟩ := fQ.and (eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 (fΦ i b))
  obtain ⟨N₁, le, witness, inS, inΨ⟩ := ((eventually_le_atBot N).and (witness.and
    ((finite.eventually_all.2 fun x hx => eventually_mem_listed e k (hS x hx)).and
      (eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 fun a => eventually_mem_listed e k (small i b a))))).exists
  replace fQ (ν) (h : ν ∈ N₁) := (fixed ν (le h)).1
  replace fΦ (i b a ν) (h : ν ∈ N₁) := (fixed ν (le h)).2 i b a
  obtain ⟨N₂, σ, comm, roots, roots'⟩ := exists_level_hasRoots ℓ k N₁
  have inj : Injective σ := fun a b eq => RingOfIntegers.algebraMap.injective _ Ω (by rw [← comm, eq, comm])
  obtain ⟨W⟩ := windows N₂.Fixed (T.emb.comp (algebraMap _ Ω))
  obtain ⟨A, meas, cover, depth⟩ := exists_sets ℓ T (T.places.field (T.emb.comp (algebraMap N₂.Fixed Ω)))
  have regular (γ : Gal(Ω/ℚ)) (z) (h : z * entries k (descend N₁ (conj γ Q)) = 0) : z = 0 := funext fun j =>
    (mul_eq_zero.1 (congrFun h j)).resolve_right fun zero => ne j ((smul_eq_zero_iff_eq γ).1 (by rw [← entries_descend fQ, zero, map_zero]))
  let M (i) (γ : Gal(Ω/ℚ)) := graphRows (entries k (descend N₁ (conj γ Q))) (.of fun a b => entries k (descend N₁ (conj γ (Φ i b a))))
  refine ⟨N, N₁, N₂, stacksAt W inj ℓ k, M, A, hN, fun i B large => isRegular_filt_stacksAt_crude T 1 W inj (E := M i)
    (fun γ => freeRows_graphRows (regular γ) _) (fun γ a b j => ?_) (fun γ h => ?_) one_pos le_rfl (by rwa [one_pow, mul_one]), meas, cover,
    fun B band ⟨𝔓, sub⟩ => ?_⟩
  · apply RingOfIntegers.algebraMap.injective _ Ω
    rw [show ∀ z : 𝓞 N₂.Fixed, algebraMap _ (𝓞 Ω) (AlgEquiv.restrictNormalHom N₂.Fixed γ • z) = γ • algebraMap _ _ z from
      fun z => RingOfIntegers.ext (γ.restrictNormal_commutes _ z.1), comm, comm]
    obtain b | b := b
    · simp [M, graphRows, entries_descend (fΦ _ _ _), -conj_one]
    · by_cases same : a = b <;> simp [M, graphRows, same, entries_descend fQ, -conj_one]
  · simp only [M, (fixed γ h).1, (fixed γ h).2, conj_one]
  obtain ⟨τ, eq⟩ := exists_prime_turned e (𝔓 := 𝔓.1) ((𝔓.1.one_le_ord_algebraMap_iff (K := N₂.Fixed) (Nat.cast_ne_zero.2 hℓ.out.ne_zero)).1
    (one_le_ord (pow_one _) 𝔓.2))
  have laws := onBand T W inj roots roots' (turned N₂.Fixed e τ) band (eq ▸ depth 𝔓 B band sub)
  rw [show (ringOfIntegersToZbar (turned N₂.Fixed e τ)).comp σ = ringOfIntegersToZbar (turned N₁.Fixed e τ) from
    RingHom.ext fun a => congrArg (fun z => ringOfIntegersToZbar e (τ • z)) (comm a)] at laws
  refine ⟨τ, _, laws, witness τ, fun x hx => inS x hx τ, fun i b a => inΨ i b a τ, fun i γ =>
    ⟨_, ρ (τ * γ)⁻¹, _, _, (cyclo ℓ (τ * γ)).isUnit.pow w, by rw [← map_mul, mul_inv_cancel, map_one], regular γ, rfl, ?_, fun a b => ?_⟩⟩
  · rw [turned_descend e fQ]; exact hQ _
  · rw [turned_descend e (fΦ _ _ _)]; exact hΦ ..

end FontaineMazurTheory.Witt
