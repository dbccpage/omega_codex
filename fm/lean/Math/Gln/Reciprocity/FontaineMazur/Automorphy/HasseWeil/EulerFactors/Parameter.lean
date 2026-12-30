import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Places
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Induced
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Main

noncomputable section

open NumberField IsDedekindDomain Matrix Polynomial Filter Topology MeasureTheory

namespace FontaineMazurTheory.Automorphy.Sharp

open Character Character.Euler Traces.Galois Local Local.Parameters

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔} {σ : PadicAlgCl ℓ →+* ℂ} {p : Nat.Primes}

private theorem traceOn_eq_mean {k C : Type} [Field k] [CharZero k] [Fintype C] [Nonempty C] {U V : Submodule k (Fin r → k)}
    {M : C → Matrix (Fin r) (Fin r) k} {Φ : Matrix (Fin r) (Fin r) k} (le : V ≤ U) (keeps : ∀ c, ∀ v ∈ U, (M c).mulVecLin v ∈ U)
    (into : ∀ v ∈ U, ∑ c, M c *ᵥ v ∈ V) (eq : ∀ c, ∀ v ∈ V, M c *ᵥ v = Φ *ᵥ v) :
    traceOn Φ V = (Fintype.card C : k)⁻¹ * ∑ c, LinearMap.trace k U ((M c).mulVecLin.restrict (keeps c)) := by
  obtain ⟨E, hE⟩ : ∃ E : U →ₗ[k] V, ∀ v, (E v).val = ∑ c, M c *ᵥ v :=
    ⟨(∑ c, (M c).mulVecLin).restrict (p := U) (q := V) (by simpa using into), by simp⟩
  rw [traceOn_eq ((Fintype.card C : k)⁻¹ • (E ∘ₗ Submodule.inclusion le)) fun v => ?_, map_smul, smul_eq_mul,
    LinearMap.trace_comp_comm', ← map_sum]
  · exact congrArg _ (congrArg _ (LinearMap.ext fun v => Subtype.ext (by simp [hE])))
  simp only [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.comp_apply, hE, Submodule.coe_inclusion, eq _ _ v.2]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (by simp)]

theorem powerSum_eq_traceOn {R : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} (h : P.MatchesAt σ R w p) {j : ℕ} {φ : (𝔔 p).group} (pos : 0 < j)
    (deg : HasDegree j φ) : P.powerSum p j = σ (traceOn (R φ).val (fixedVectors R ((𝔔 p).ideal.inertia _))) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  have iff (ι : Gal(Ω/ℚ)) (v) : ((R ι).val - 1) ^ 1 *ᵥ v = 0 ↔ (R ι).val *ᵥ v = v := by rw [pow_one, sub_mulVec, one_mulVec, sub_eq_zero]
  have le : fixedVectors R ((𝔔 p).ideal.inertia _) ≤ monodromyKernel R (𝔔 p) 1 := fun v hv =>
    Submodule.subset_span (.of_forall fun ι zero => (iff ..).2 (hv _ (isFrobeniusPow_zero.1 zero)))
  have near : ∀ᶠ ι : (𝔔 p).group in 𝓝 1, HasDegree 0 ι → ∀ v ∈ monodromyKernel R (𝔔 p) 1, (R ι).val *ᵥ v = v := by
    obtain ⟨s, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (monodromyKernel R (𝔔 p) 1))
    filter_upwards [s.eventually_all.2 fun v hv => sub hv] with ι all zero v hv
    exact LinearMap.eqOn_span (f := (R ι).val.mulVecLin) (g := .id) (fun u hu => (iff ..).1 (all u hu zero)) (eq.le hv)
  obtain ⟨C, _, _, x, zero, swap⟩ := WeilDeligne.exists_transversal (near.and (P.eventually_rep_eq_one p))
  choose keeps eq using fun c => h.trace_eq 1 j (φ * x c) pos (deg.mul (zero c))
  have first : Fintype.card C * P.powerSum p j = ∑ c, P.traceOn p 1 j (φ * x c) := by
    simp only [Parameter.powerSum, Parameter.roots, Parameter.traceOn, Multiset.map_bind, Multiset.sum_bind]
    rw [← Multiset.sum_map_sum, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    have mean := PrimeAbove.integral_congr fun ψ => swap (f := fun ψ => (a.rep ψ).trace) (ψ := ψ)
      (fun ψ _ ι hι _ => by simp only [map_mul, hι.2 a ha, mul_one]) deg
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun c _ => by
      simpa only [map_mul] using a.integrable (fun A => (a.rep (x c) * A).trace) j] at mean
    simp only [PrimeAbove.integral_mul_left (zero _) j fun ψ => (a.rep ψ).trace, zero_add] at mean
    simp only [Block.traceOn, ← Finset.sum_mul, mean, a.powerSum_eq pos]
    simp; ring
  have into (v) (hv : v ∈ monodromyKernel R (𝔔 p) 1) :
      ∑ c, (R (φ * x c).val).val *ᵥ v ∈ fixedVectors R ((𝔔 p).ideal.inertia Gal(Ω/ℚ)) := fun τ mem => by
    have same {ψ} (k : HasDegree j ψ) := swap (f := fun ψ => (R ψ.val).val *ᵥ v)
      (fun ψ _ ι hι zero => by simp only [Subgroup.coe_mul, ← act_act, hι.1 zero v hv]) k deg
    have k := (isFrobeniusPow_zero (q := p)).2 mem
    have moved := (same (zero_add j ▸ HasDegree.mul (φ := ⟨τ, (𝔔 p).mem_group k⟩) k deg)).trans (same deg).symm
    simpa only [mulVec_sum, act_act, Subgroup.coe_mul, mul_assoc] using moved
  have second := traceOn_eq_mean (Φ := (R φ).val) le keeps into fun c v hv => by
    rw [Subgroup.coe_mul, ← act_act, hv _ (isFrobeniusPow_zero.1 (zero c))]
  rw [second, map_mul, map_inv₀, map_natCast, map_sum, mul_div_assoc, Finset.sum_div, eq_inv_mul_iff_mul_eq₀ (by simp), first]
  exact Finset.sum_congr rfl fun c _ => eq c

private theorem prod_eq_of_powerSums {ι : Type} {Y : Multiset ℂ} {T : Finset ι} {f : ι → ℕ} {Z : ι → Multiset ℂ} (pos : ∀ c, 0 < f c)
    (h : ∀ j > 0, (Y.map (· ^ j)).sum = ∑ c ∈ T, f c * powerSum (f c) (Z c) j) (x : ℂ) :
    (Y.map (1 - · * x)).prod = ∏ c ∈ T, ((Z c).map (1 - · * x ^ f c)).prod := by
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = T.val.bind fun c => (Z c).bind (nthRoots (f c)) := ⟨_, rfl⟩
  have eq : Y + .replicate Y'.card 0 = Y' + .replicate Y.card 0 := Linear.eq_of_powerSums fun j => by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [add_comm]
    suffices (Y.map (· ^ j)).sum = (Y'.map (· ^ j)).sum by simpa [hj.ne']
    simp only [h j hj, hY, Multiset.map_bind, Multiset.sum_bind, Poles.sum_nthRoots (pos _), powerSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [Multiset.sum_map_mul_left]
  simpa [hY, Multiset.map_bind, Poles.prod_nthRoots (pos _)] using congrArg (fun Y : Multiset ℂ => (Y.map (1 - · * x)).prod) eq

variable [IsAlgClosed Ω] [Inputs.EllipticCurves]

theorem exists_belongs_gamma (h : IsComplete σ 𝒮) {τ} (ar : IsArithmetic bad ⊤ w τ) :
    ∃ P, Belongs σ 𝒮 w τ P ∧ ∀ z ∈ P.gamma, ∃ k : ℕ, (k ≤ w + 2 ∧ k % 2 = w % 2) ∧ k / 2 = z := by
  obtain ⟨n, χ, part, rfl⟩ := ar.isTrace.exists_eq_sum
  choose P mem traces using fun i => h.exists_mem (ar.of_isSummand (part i).2) (part i).1
  refine ⟨∑ i, P i, ⟨sum_mem fun i _ => AddSubmonoid.subset_closure (mem i), (eventually_all.2 traces).mono fun _ => Parameter.hasTraces_sum _⟩,
    fun z hz => ?_⟩
  obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 ((map_sum (AddMonoidHom.mk ⟨Parameter.gamma, Parameter.gamma_zero⟩ Parameter.gamma_add) P _).subst
    (motive := (z ∈ ·)) hz)
  obtain ⟨r, ρ, irr, eq⟩ := exists_isIrreducibleArithmetic (ar.of_isSummand (part i).2) (part i).1
  have alg := h.isAlgebraic (fun _ _ members => h.logConductor members) irr (mem i) (by have := traces i; rwa [← eq] at this)
  obtain ⟨⟨A, t⟩, hA, hz⟩ := Multiset.mem_bind.1 hz
  obtain rfl : t = 0 := alg.shift_eq _ hA
  have angle (k) (hk : k ∈ A.angles) := alg.angles k (Multiset.mem_bind.2 ⟨_, hA, hk⟩)
  cases A with
  | character odd =>
    obtain ⟨a, b, sum, diff⟩ := angle 0 (by simp [RealType.angles])
    obtain rfl : z = if odd then 1 else 0 := by simpa [RealType.gamma] using hz
    cases odd
    exacts [⟨0, by omega, by simp⟩, ⟨2, by omega, by simp⟩]
  | induced k =>
    obtain ⟨a, b, sum, diff⟩ := angle k (by simp [RealType.angles])
    obtain rfl | rfl : z = k / 2 ∨ z = k / 2 + 1 := by simpa [RealType.gamma] using hz
    exacts [⟨k, by omega, rfl⟩, ⟨k + 2, by omega, by push_cast; ring⟩]

def localFactor (w : ℕ) (𝔭 : HeightOneSpectrum (𝓞 F)) (f : ℂ[X]) (s : ℂ) : ℂ :=
  (f.roots.map fun α => (1 - α * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod

theorem exists_parameter [Algebra F Ω] (h : IsComplete σ 𝒮) {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)} {Q} (cont : Continuous ρ)
    (ar : IsArithmetic bad (inclusion Ω F).range w (extendedTrace ρ)) (hQ : HasFactors ρ Q) :
    ∃ (P : Parameter 𝔔) (N : ℕ) (μ : Multiset ℕ), P.HasEquation N ∧ P.gamma = μ.map (fun k : ℕ => (k : ℂ) / 2) ∧
      (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧
      (∀ p, (P.roots p).card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ P.roots p, ‖α‖ ≤ 1) ∧ ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → ∀ s,
        (Parameter.Factors.factor P p s)⁻¹ = ∏ 𝔭 ∈ primesAbove F {(p : ℕ)}, localFactor w 𝔭 ((Q 𝔭).map σ) s := by
  obtain ⟨R, Φ, cont, induced, trace⟩ := exists_induction cont
  replace ar := trace ▸ ar.induce
  obtain ⟨P, belongs, gamma⟩ := exists_belongs_gamma h ar
  obtain ⟨N, equation⟩ := h.exists_equation belongs.mem
  have bounded := h.isBounded belongs.mem
  have rank : P.rank = r * Module.finrank ℚ F := by
    obtain ⟨p, traces⟩ := belongs.traces.exists
    exact Nat.cast_injective (R := ℂ) (((bounded.trace_one p).symm.trans (traces 0 1 hasDegree_one)).trans (by simp [mul_comm]))
  choose! k hk eq using gamma
  refine ⟨P, N, P.gamma.map k, equation, by rw [Multiset.map_map]; exact ((Multiset.map_congr rfl eq).trans (Multiset.map_id' _)).symm,
    ⟨by rw [Multiset.card_map, Phase.card_gamma, rank], Multiset.forall_mem_map_iff.2 hk⟩,
    fun p => ⟨rank ▸ bounded.card_roots p, h.norm_root_le ar belongs p⟩, fun p ne s => ?_⟩
  obtain ⟨φ, deg⟩ := (𝔔 p).exists_degree 1
  rw [Parameter.Factors.factor, prod_eq_of_powerSums (T := primesAbove F {(p : ℕ)}) residueDegree_pos
    (Z := fun 𝔭 => ((Q 𝔭).roots.map σ).map (· / ((√(p : ℕ) : ℝ) : ℂ) ^ (residueDegree 𝔭 * w))) fun j pos => ?_, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun 𝔭 mem => ?_
    rw [localFactor, (IsAlgClosed.splits _).roots_map, Multiset.prod_map_inv, absNorm_cpow, ← pow_residueDegree, mem_primesAbove_singleton.1 mem,
      Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    simp only [Multiset.map_map, Function.comp_def, div_eq_mul_inv, mul_assoc]
  refine (powerSum_eq_traceOn (h.matchesAt cont ar belongs ne) (φ := φ ^ j) pos (by simpa using deg.pow j)).trans ?_
  simp only [Subgroup.coe_pow, hQ.traceOn_eq induced deg, map_sum, Finset.sum_div, map_mul, map_natCast, mul_div_assoc,
    powerSum_map_div σ (residueDegree_pos _)]

end FontaineMazurTheory.Automorphy.Sharp
