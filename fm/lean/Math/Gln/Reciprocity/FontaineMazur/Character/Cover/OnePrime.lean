import Gln.Reciprocity.FontaineMazur.Character.Cover.Faithful
import Gln.Reciprocity.FontaineMazur.Character.Cover.CentralFrobenius
import Gln.Reciprocity.FontaineMazur.Character.Cover.MatrixGroup
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Quotient
import Gln.Reciprocity.FontaineMazur.Cover.Main

open MeasureTheory Filter Topology FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {K Q H : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  [Group H] [SheetGroup H] [Group Q] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ p : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
  {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} {π : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup}
  {f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem ae_map_of_continuous {μ : Measure K} [IsFiniteMeasure μ] {r : K → H} (cont : Continuous r) {A : H → Prop}
    (h : ∀ᵐ k ∂μ, A (r k)) : ∀ᵐ y ∂μ.map r, A y := by
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (le_of_forall_gt fun ε pos => ?_))
  obtain ⟨O, sub, isOpen, small⟩ := Set.exists_isOpen_lt_of_lt _ ε ((ae_iff.1 h).trans_lt pos)
  refine (measure_mono (t := (r '' Oᶜ)ᶜ) ?_).trans_lt ?_
  · rintro _ hy ⟨k, hk, rfl⟩
    exact hk (sub hy)
  rw [Measure.map_apply cont.measurable (cont.isClosedMap _ isOpen.isClosed_compl).measurableSet.compl]
  refine lt_of_le_of_lt (measure_mono fun k hk => ?_) small
  exact by_contra fun out => hk ⟨k, out, rfl⟩

omit [IsGalois ℚ Ω] in
theorem IsList.conj_eq (h : IsList bad q w list) (hτ : τ ∈ list) {γ γ' : Gal(Ω/ℚ)} (eq : q γ = q γ') (g : Gal(Ω/ℚ)) :
    τ (γ⁻¹ * g * γ) = τ (γ'⁻¹ * g * γ') := by
  obtain ⟨H, le, ar, -⟩ := h.member τ hτ
  rw [← ar.isTrace.conj (γ⁻¹ * γ') (le (by simp [eq])) (γ⁻¹ * g * γ)]
  simp [mul_assoc]

theorem IsList.exists_level [Finite Q] (h : IsList bad q w list) (prime : p.Prime) (good : p ∉ bad) :
    ∃ U ≤ h.level, inertiaOutside Ω bad ≤ U.toSubgroup ∧ ∀ φ φ' : Gal(Ω/ℚ), IsGoodFrobenius bad p φ →
      IsGoodFrobenius bad p φ' → (φ : _ ⧸ U.toSubgroup) = φ' → ∀ τ ∈ list, ∀ i : ℕ, τ (φ ^ i) = τ (φ' ^ i) := by
  choose H _ ar _ using fun τ : list => h.member τ τ.2
  let Φ (g : Gal(Ω/ℚ)) (τ : list) (i : ℕ) := τ.1 (g ^ i)
  have cont : Continuous Φ := continuous_pi fun τ => continuous_pi fun i => (ar τ).continuous.comp (continuous_pow i)
  have unramified (g) {s} (hs : s ∈ inertiaOutside Ω bad) : Φ (g * s) = Φ g := funext₂ fun τ i => by
    simpa using (ar τ).unramified ((g ^ i)⁻¹ * (g * s) ^ i)
      (by rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hs]) (g ^ i)
  obtain ⟨a, ha⟩ : ∃ a : Q → _, ∀ φ, IsGoodFrobenius bad p φ → ∃ c, Φ φ = a c := by
    choose x hx using h.onto
    refine ⟨fun c τ i => τ.1 ((x c)⁻¹ * Primes.frob Ω p ^ i * x c), fun φ hφ => ?_⟩
    obtain ⟨γ, s, hs, rfl⟩ := (isGoodFrobenius_frob Ω prime good).exists_eq hφ
    refine ⟨q γ, (unramified _ hs).trans (funext₂ fun τ i => .trans (congrArg τ.1 ?_) (h.conj_eq τ.2 (hx _).symm _))⟩
    simpa using conj_pow (i := i) (a := γ⁻¹) (b := Primes.frob Ω p)
  have tube : ∀ᶠ g in 𝓝 1, ∀ c c', a c ≠ a c' → ∀ φ ∈ {φ | Φ φ = a c}, Φ (φ * g) ≠ a c' :=
    eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2 fun ne =>
      (isClosed_eq cont continuous_const).isCompact.eventually_forall_of_forall_eventually fun φ (eq : Φ φ = _) =>
        (cont.comp (continuous_snd.mul continuous_fst)).continuousAt.eventually_ne (by simpa [eq])
  obtain ⟨O, hO, isOpen, one⟩ := eventually_nhds_iff.1 (tube.and (h.isOpen.eventually_mem q.ker.one_mem))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  refine ⟨⟨⟨N.toSubgroup ⊔ inertiaOutside Ω bad, Subgroup.isOpen_mono le_sup_left N.isOpen⟩, Subgroup.sup_normal _ _⟩,
    show N.toSubgroup ⊔ _ ≤ q.ker from sup_le (fun g hg => (hO g (hN hg)).2) h.inertia_le, le_sup_right,
    fun φ φ' hφ hφ' eq τ hτ i => congrFun₂ (?_ : Φ φ = Φ φ') ⟨τ, hτ⟩ i⟩
  obtain ⟨n, hn, s, hs, e⟩ := Subgroup.mem_sup_of_normal_right.1 (QuotientGroup.eq.1 eq)
  obtain ⟨c, hc⟩ := ha φ hφ
  obtain ⟨c', hc'⟩ := ha φ' hφ'
  by_contra ne
  refine (hO n (hN hn)).1 c c' (by rwa [← hc, ← hc']) φ hc ?_
  rw [← unramified _ hs, mul_assoc, e, mul_inv_cancel_left, hc']

namespace ReadsList

variable [IsAlgClosed Ω] (R : ReadsList σ bad w list G V π f) (h : IsList bad q w list)

include R h

theorem exists_hasCurve {r : K →* H} (cont : Continuous r) (onto : Function.Surjective r) :
    ∃ law : Cover.FrobeniusLaw H, HasCurve law ∧ law.bad = bad ∧ ∀ p ∉ bad, law.measure p = (V.law p).map r := by
  obtain ⟨law, W, eq, map, marks⟩ := R.cover.hasMarks R.base (fun _ => R.separates_all h) r cont onto
  obtain ⟨_, _, _, _, -, curve⟩ := Cover.exists_curve R.base marks
  exact ⟨law, ⟨_, _, _, _, _, curve⟩, eq, fun p good => (map p good).1⟩

variable [Finite Q]

theorem ae_frobenius (ne : list.Nonempty) (prime : p.Prime) (good : p ∉ bad) : ∀ᵐ k ∂V.law p, ∃ φ, IsGoodFrobenius bad p φ ∧
    π h.level k = φ ∧ ∀ τ ∈ list, ∀ i : ℕ, f τ (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ) := by
  obtain ⟨U, le, hU, same⟩ := h.exists_level prime good
  filter_upwards [h.finite.eventually_all.2 fun τ hτ => ae_all_iff.2 fun i =>
    R.exact p prime good (R.separates_all h prime good) τ hτ i U hU] with k hk
  obtain ⟨φ, hφ, image, -⟩ := hk _ ne.some_mem 0
  refine ⟨φ, hφ, R.compatible U _ hU le k φ image, fun τ hτ i => ?_⟩
  obtain ⟨φ', hφ', image', eq⟩ := hk τ hτ i
  rw [eq, same φ φ' hφ hφ' (image.symm.trans image') τ hτ]

theorem ae_conj (hτ : τ ∈ list) {κ : K} {γ : Gal(Ω/ℚ)} (eq : π h.level κ = γ) (prime : p.Prime) (good : p ∉ bad) :
    ∀ᵐ k ∂V.law p, f (fun g => τ (γ⁻¹ * g * γ)) k = f τ (κ⁻¹ * k * κ) := by
  obtain ⟨U, le, hU, same⟩ := h.exists_level prime good
  obtain ⟨H, _, _, r, π', f', cont, onto, -, hπ, hf⟩ := exists_sheetGroup (R.isOpen U hU) h.finite R.continuous fun _ => R.finite
  obtain ⟨law, curve, -, map⟩ := R.exists_hasCurve h cont onto
  have reads (τ hτ) := R.exact p prime good (R.separates_all h prime good) τ hτ 1 U hU
  simp only [pow_one, one_mul] at reads
  have central := (curve.measurePreserving_conj p (r κ)).quasiMeasurePreserving
  rw [map p good] at central
  filter_upwards [reads _ (h.conj_mem τ hτ γ), ae_of_ae_map cont.aemeasurable (central.ae (ae_map_of_continuous cont
    (A := fun y => ∃ φ, IsGoodFrobenius bad p φ ∧ π' y = φ ∧ f' τ y = σ (τ φ) / (√p : ℝ) ^ w τ)
    (by simpa only [hπ, (hf τ hτ).2.1] using reads τ hτ)))] with k ⟨φ, hφ, image, value⟩ ⟨φ', hφ', image', value'⟩
  obtain ⟨γ', hγ⟩ := QuotientGroup.mk_surjective (π U κ)
  have := same _ φ' (hφ.conj γ') hφ' (by simp [← image', hπ, image, hγ]) τ hτ 1
  rw [pow_one, pow_one] at this
  rw [← map_inv, ← map_mul, ← map_mul, (hf τ hτ).2.1] at value'
  rw [value, value', h.weight_conj τ hτ, ← this, h.conj_eq hτ (γ' := γ')]
  exact congrArg (QuotientGroup.kerLift q) (eq.symm.trans (R.compatible U _ hU le κ γ' hγ.symm))

theorem conj (hτ : τ ∈ list) {κ : K} {γ : Gal(Ω/ℚ)} (eq : π h.level κ = γ) (k : K) :
    f (fun g => τ (γ⁻¹ * g * γ)) k = f τ (κ⁻¹ * k * κ) := by
  have cont : Continuous fun k => dist (f (fun g => τ (γ⁻¹ * g * γ)) k) (f τ (κ⁻¹ * k * κ)) :=
    (R.continuous _ (h.conj_mem τ hτ γ)).dist ((R.continuous τ hτ).comp (by fun_prop))
  by_contra ne
  refine (cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (.of_compactSpace _) (fun _ => dist_nonneg)
    (dist_ne_zero.2 ne)).not_ge (integral_le_of_hasMean R.base R.cover.isCover cont (.const 0) fun ε pos => ?_)
  filter_upwards [Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem] with p good prime
  rw [integral_eq_zero_of_ae ((R.ae_conj h hτ eq prime good).mono fun _ => dist_eq_zero.2)]
  simpa using pos.le

theorem exists_isCover (ne : list.Nonempty) : ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (law : Cover.FrobeniusLaw H)
    (π : H →* Q) (f : _), IsCover σ bad q w list law π f := by
  obtain ⟨e, he⟩ : ∃ e : _ ⧸ h.level.toSubgroup ≃* Q, ∀ γ : Gal(Ω/ℚ), e γ = q γ :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective q h.onto, fun _ => rfl⟩
  obtain ⟨H, _, _, r, π', f', cont, onto, isOpen, hπ, hf⟩ :=
    exists_sheetGroup (R.isOpen h.level h.inertia_le) h.finite R.continuous fun _ => R.finite
  obtain ⟨law, curve, eq, map⟩ := R.exists_hasCurve h cont onto
  have rank (τ hτ) := (hf τ hτ).2.2.trans (R.rank_le τ hτ)
  have iff (k γ) : e.toMonoidHom.comp π' (r k) = q γ ↔ π h.level k = γ := by simp [← he, hπ]
  refine ⟨H, _, _, law, e.toMonoidHom.comp π', f', h.onto.forall.2 fun γ => ?_,
    Subgroup.isOpen_mono (fun k hk => by simpa using hk) isOpen, curve, fun τ hτ => (hf τ hτ).1,
    fun τ hτ => Module.rank_lt_aleph0_iff.1 ((rank τ hτ).trans_lt Cardinal.natCast_lt_aleph0),
    fun τ hτ => Module.finrank_le_of_rank_le (rank τ hτ),
    fun τ hτ => onto.forall.2 fun κ γ image => onto.forall.2 fun k => ?_, fun p => ?_⟩
  · obtain ⟨k, hk⟩ := R.onto h.level h.inertia_le γ
    exact ⟨r k, (iff k γ).2 hk⟩
  · rw [← map_inv, ← map_mul, ← map_mul, (hf τ hτ).2.1, (hf _ (h.conj_mem τ hτ γ)).2.1, R.conj h hτ ((iff κ γ).1 image)]
  by_cases good : law.Good p
  swap; · simp [law.measure_eq_zero good]
  rw [map p (eq ▸ good.2)]
  refine ae_map_of_continuous cont ((R.ae_frobenius h ne good.1 (eq ▸ good.2)).mono fun k ⟨φ, hφ, image, value⟩ =>
    ⟨φ, hφ, (iff k φ).2 image, fun τ hτ i => ?_⟩)
  rw [← map_pow, (hf τ hτ).2.1, value τ hτ]

end ReadsList

end FontaineMazurTheory.Character
