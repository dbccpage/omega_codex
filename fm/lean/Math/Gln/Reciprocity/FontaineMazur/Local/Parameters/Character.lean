import Gln.Reciprocity.FontaineMazur.Local.Parameters.LocalTerms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Character.Means

open MeasureTheory Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local.Parameters
open scoped Matrix

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace} {G : Ground Λ}
  {ℓ : ℕ} [Fact ℓ.Prime] {T : Tower K Ω G} {σ : PadicAlgCl ℓ →+* ℂ} {w w' r : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {χ χ' : K → ℂ} {bad : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {U : K → Matrix (Fin r) (Fin r) ℂ}

namespace Parameters.Realised

theorem continuous (h : T.Realises σ H w τ U) : Continuous fun k => (U k).trace := by
  obtain ⟨C, le⟩ := h.lipschitz
  refine (continuous_matrix fun i j => continuous_iff_continuousAt.2 fun b => tendsto_sub_nhds_zero_iff.1 ?_).matrix_trace
  exact squeeze_zero_norm (le · b i j) ((continuous_const.mul (T.continuous_lieDist continuous_id continuous_const)).tendsto' b 0 (by simp))

theorem isTrace (h : T.Realises σ H w τ U) : IsTrace (H.comap T.gal) fun k => (U k).trace := by
  refine ⟨fun k m => by simp [h.zero m], r, (Submonoid.subtype _).comp (MonoidHom.mk' (G := Matrix.unitaryGroup (Fin r) ℂ)
    (fun k => ⟨U k, h.unitary k.2⟩) fun a b => Subtype.ext (h.map_mul a.2 b.2)), fun _ => rfl⟩

open scoped ComplexOrder in
theorem eq_one_of_trace {A : Matrix.unitaryGroup (Fin r) ℂ} (h : A.1.trace = r) : A = 1 := by
  have : A.1ᴴ * A.1 = 1 := A.2.1
  exact Subtype.ext (sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (by simp [sub_mul, mul_sub, this, h])))

theorem exists_level {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (T : Tower K Ω G) (U : K →* A) (cont : Continuous U) :
    ∃ N : Level Ω, ∀ k, T.gal k ∈ N → T.rep k = 1 → U k = 1 := by
  have closed (N : Level Ω) : IsClosed {k | T.gal k ∈ N ∧ T.rep k = 1} :=
    (N.toOpenSubgroup.isClosed.preimage T.continuous_gal).inter (isClosed_eq T.continuous_rep continuous_const)
  have norm : Continuous fun k => ‖U k - 1‖ := by fun_prop
  obtain ⟨N, small⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun N : Level Ω => {k | T.gal k ∈ N ∧ T.rep k = 1}) (U := {k | ‖U k - 1‖ < 1})
    (fun N M => ⟨N ⊓ M, fun _ h => ⟨h.1.1, h.2⟩, fun _ h => ⟨h.1.2, h.2⟩⟩) closed fun k m => by
      rw [T.faithful (Level.eq_one_of_forall_mem fun N => (Set.mem_iInter.1 m N).1) (Set.mem_iInter.1 m default).2]
      exact (norm.tendsto 1).eventually_lt_const (by simp)
  obtain ⟨x, mem, max⟩ := (closed N).isCompact.exists_isMaxOn ⟨1, by simp⟩ norm.continuousOn
  have sq : ‖U (x * x) - 1‖ ≤ ‖U x - 1‖ := max (a := x * x) (by simp [mem.2, mul_mem mem.1 mem.1])
  have := norm_sub_le_of_le sq (norm_mul_le (U x - 1) (U x - 1))
  rw [show U (x * x) - 1 - (U x - 1) * (U x - 1) = (2 : ℝ) • (U x - 1) by rw [map_mul, two_smul]; noncomm_ring, norm_smul, Real.norm_two] at this
  have lt : ‖U x - 1‖ < 1 := small mem
  exact ⟨N, fun k a b => sub_eq_zero.1 (norm_le_zero_iff.1 ((max (a := k) ⟨a, b⟩).trans (by nlinarith [norm_nonneg (U x - 1)])))⟩

theorem shows {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P} (sys : IsSystem 𝒮) (b : Belongs σ 𝒮 w τ P)
    (ar : IsArithmetic bad ⊤ w τ) {K' : Type} [Group K'] [SheetGroup K'] {law : Cover.FrobeniusLaw K'} {ψ : K' → ℂ}
    (char : Automorphy.Completion.IsCharacter ψ) (h : ∀ᶠ p in cofinite, law.Good p → ∀ (j : ℕ) c,
      (∀ φ, Primes.IsFrobenius p φ → σ (τ (φ ^ j)) / (√p : ℝ) ^ (j * w) = c) → ∀ᵐ k ∂law.measure p, ψ (k ^ j) = c) :
    P.Shows law ψ := by
  refine ⟨char, ?_⟩
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (h.and (bad.eventually_cofinite_notMem.and
    law.bad.eventually_cofinite_notMem)), b.traces, (sys.isBounded b.mem).unramified] with p ⟨h, good, good'⟩ traces unr j
  have : IsProbabilityMeasure (law.measure p) := ⟨by simp [law.measure_univ, p.2, good']⟩
  refine (integral_congr_ae (h ⟨p.2, good'⟩ j (P.powerSum p j) fun φ fr => ?_)).trans (by simp)
  obtain ⟨x, one⟩ := (𝔔 p).exists_degree 1
  have deg : HasDegree j (x ^ j) := by simpa using one.pow j
  rw [unr.powerSum_eq deg, traces j _ deg, ar.apply_pow_eq (φ' := x.val) ⟨p.2, good, fr⟩
    ⟨p.2, good, _, (𝔔 p).isMaximal, (𝔔 p).mem, by simpa [HasDegree] using one⟩]
  rfl

end Parameters.Realised

namespace Tower

variable (T σ w τ χ) in
structure HasCharacter : Prop where
  isArithmetic : ∃ bad, IsArithmetic bad ⊤ w τ
  continuous : Continuous χ
  isTrace : IsTrace ⊤ χ
  eq : ∀ᶠ p : ℕ in cofinite, p.Prime → ∀ v, T.prime v = p → ∀ i : ℕ,
    χ (T.sheet v ^ i) = σ (τ (T.gal (T.sheet v) ^ i)) / (√p : ℝ) ^ (i * w)

theorem Realises.hasCharacter (h : T.Realises σ ⊤ w τ U) (ar : IsArithmetic bad ⊤ w τ) :
    T.HasCharacter σ w τ fun k => (U k).trace :=
  ⟨⟨_, ar⟩, Realised.continuous h, Realised.isTrace h, T.bad.eventually_cofinite_notMem.mono <| by
    rintro _ good hp v rfl i; simpa using h.trace_eq v hp good 1 i⟩

theorem Realises.hasCharacter_ind (h : T.Realises σ H w τ U) (ar : IsArithmetic bad H w τ) :
    T.HasCharacter σ w (ind H τ) (ind (H.comap T.gal) fun k => (U k).trace) := by
  have fin := ar.finiteIndex
  have : (H.comap T.gal).FiniteIndex := ⟨by rw [H.index_comap_of_surjective T.surjective_gal]; exact fin.1⟩
  obtain ⟨d, x, hx⟩ := exists_isTransversal (le_top (a := H.comap T.gal))
  have hy : IsTransversal H ⊤ fun i => T.gal (x i) :=
    ⟨le_top, fun _ => trivial, T.surjective_gal.forall.2 fun k _ => by simpa using hx.existsUnique k trivial⟩
  have tr := Realised.isTrace h
  have sum := hx.ind_eq (τ := fun k => (U k).trace) tr.conj
  refine ⟨⟨_, ar.induce⟩, ?_, tr.induce, T.bad.eventually_cofinite_notMem.mono ?_⟩
  · exact (continuous_finset_sum .univ fun i _ => (Realised.continuous h).comp
      (show Continuous fun k => (x i)⁻¹ * k * x i by fun_prop)).congr fun k => by simp [sum]
  · rintro _ good hp v rfl i
    simp [sum, hy.ind_eq ar.isTrace.conj, h.trace_eq v hp good, Finset.sum_div]

variable (T σ) in
theorem hasCharacter_of_isLocallyConstant (ar : IsArithmetic bad ⊤ 0 τ) (h : IsLocallyConstant τ) :
    T.HasCharacter σ 0 τ fun k => σ (τ (T.gal k)) := by
  obtain ⟨n, ρ, e⟩ := ar.isTrace.exists_rep
  exact ⟨⟨_, ar⟩, (h.comp σ).continuous.comp T.continuous_gal, IsTrace.comp (H := ⊤) (τ := σ ∘ τ)
    ⟨by simp, n, σ.mapMatrix.toMonoidHom.comp ρ, fun g => by simp [e, Matrix.trace]⟩ T.gal, .of_forall (by simp)⟩

variable (T σ) in
theorem hasCharacter_one : T.HasCharacter σ 0 1 1 := by
  simpa [Pi.one_def] using T.hasCharacter_of_isLocallyConstant σ (isArithmetic_trivial (Finset.mem_singleton_self ℓ)) .one

namespace HasCharacter

variable (h : T.HasCharacter σ w τ χ)
include h

theorem mul (k : T.HasCharacter σ w' τ' χ') : T.HasCharacter σ (w + w') (τ * τ') (χ * χ') := by
  obtain ⟨S, a⟩ := h.isArithmetic
  obtain ⟨S', b⟩ := k.isArithmetic
  refine ⟨⟨S ∪ S', (a.mono Finset.subset_union_left).mul (b.mono Finset.subset_union_right)⟩, h.continuous.mul k.continuous,
    h.isTrace.mul k.isTrace, ?_⟩
  filter_upwards [h.eq, k.eq] with p a b hp v e i
  simp only [Pi.mul_apply, a hp v e, b hp v e, map_mul]; ring

theorem dual {ω : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (tate : IsTate ω) : T.HasCharacter σ w (fun g => ω g ^ w * τ g⁻¹) (star χ) := by
  obtain ⟨S, ar⟩ := h.isArithmetic
  obtain ⟨n, ρ, e⟩ := h.isTrace.exists_rep
  refine ⟨⟨S, ar.dual tate⟩, h.continuous.star, ⟨by simp, n, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ, fun g => by simp [e, Matrix.trace]⟩, ?_⟩
  filter_upwards [h.eq, S.eventually_cofinite_notMem, ({ℓ} : Finset ℕ).eventually_cofinite_notMem]
  rintro _ a good ne hp v rfl i
  simp [a hp v rfl, ar.conj_eq σ ⟨hp, good, T.isFrobenius v hp⟩, tate.apply ⟨hp, ne, T.isFrobenius v hp⟩, pow_mul]

open scoped Matrix.Norms.Operator in
theorem exists_level : ∃ N : Level Ω, ∀ k, T.gal k ∈ N → T.rep k = 1 → χ k = χ 1 := by
  obtain ⟨n, U, cont, e⟩ := h.isTrace.exists_unitary h.continuous
  obtain ⟨N, one⟩ := Realised.exists_level (A := Matrix (Fin n) (Fin n) ℂ) T ((Submonoid.subtype _).comp U) (continuous_subtype_val.comp cont)
  exact ⟨N, fun k a b => by rw [e, e, map_one]; exact congrArg _ (one k a b)⟩

theorem exists_shows {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P} (sys : IsSystem 𝒮) (b : Belongs σ 𝒮 w τ P)
    {K' : Type} [Group K'] [SheetGroup K'] {law : Cover.FrobeniusLaw K'} {π : K →* K'} {V : Cover.Places T.primes law} {Q}
    (cover : T.IsCover G π V Q) (ker : ∀ k, π k = 1 → χ k = χ 1) : ∃ ψ, P.Shows law ψ ∧ ∀ k, ψ (π k) = χ k := by
  obtain ⟨n, U, -, e⟩ := h.isTrace.exists_unitary h.continuous
  obtain ⟨U', lift⟩ : ∃ U' : K' →* Matrix.unitaryGroup (Fin n) ℂ, ∀ k, U' (π k) = U k :=
    ⟨π.liftOfSurjective cover.surjective ⟨U, fun k m => Realised.eq_one_of_trace (by simpa [e] using ker k m)⟩,
      fun _ => π.liftOfRightInverse_comp_apply ..⟩
  have eq k : (U' (π k)).1.trace = χ k := by rw [lift, e]
  have cont : Continuous fun k => (U' k).1.trace :=
    (cover.continuous.isClosedMap.isQuotientMap cover.continuous cover.surjective).continuous_iff.2 (h.continuous.congr fun k => (eq k).symm)
  refine ⟨fun k => (U' k).1.trace, Realised.shows sys b h.isArithmetic.choose_spec
    ⟨cont, by simp, n, ((Submonoid.subtype _).comp U').comp (Subgroup.subtype ⊤), fun _ => rfl⟩ (h.eq.mono fun p a good j c same => ?_), eq⟩
  have : ∀ᵐ k ∂law.weighted p, (U' (k ^ j)).1.trace = c := by
    rw [← cover.map_eq good]
    refine (ae_map_iff (cover.continuous.measurable.comp T.measurable_sheet).aemeasurable
      (isClosed_eq (cont.comp (continuous_pow j)) continuous_const).measurableSet).2 (ae_restrict_of_forall_mem (T.measurable_prime (.singleton p)) ?_)
    rintro v rfl
    simp only [Function.comp_apply]
    rw [← map_pow π, eq, a good.1 v rfl, same _ (T.isFrobenius v good.1)]
  have pos := Real.log_pos (Nat.one_lt_cast.2 good.1.one_lt)
  simpa [Cover.FrobeniusLaw.weighted, ae_iff, pos.not_ge] using this

end HasCharacter

theorem hasCharacter_prod {ι : Type} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : ι → K → ℂ}
    (h : ∀ i, T.HasCharacter σ (w i) (τ i) (χ i)) (m : Multiset ι) : T.HasCharacter σ (m.map w).sum (m.map τ).prod (m.map χ).prod := by
  induction m using Multiset.induction with
  | empty => exact T.hasCharacter_one σ
  | cons i m ih => simpa using (h i).mul ih

end Tower

end FontaineMazurTheory.Local
