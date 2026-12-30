import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Mackey
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.TameInertia
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.WeilCharacters
import Gln.Reciprocity.FontaineMazur.Character.Reduction

noncomputable section

open NumberField IsDedekindDomain Matrix Polynomial
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.Sharp

open Character Character.Euler Traces.Galois Local Local.Parameters
open Local.Monodromy (Raises raises_one)

section

variable {B Γ : Type} [CommRing B] [Group Γ] [MulSemiringAction Γ B] {𝔓 : Ideal B} {γ σ : Γ}

theorem raises_smul {q : ℕ} : Raises (γ • 𝔓) σ q ↔ Raises 𝔓 (γ⁻¹ * σ * γ) q :=
  (MulAction.surjective γ).forall.trans (forall_congr' fun x => by simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul])

theorem mem_inertia_smul : σ ∈ (γ • 𝔓).inertia Γ ↔ γ⁻¹ * σ * γ ∈ 𝔓.inertia Γ := by simp only [← raises_one, raises_smul]

end

variable {k F Ω : Type} [Field k] [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {r n : ℕ} {𝔭 : HeightOneSpectrum (𝓞 F)}
  {ρ : Gal(Ω/F) →* GL (Fin r) k} {Q : HeightOneSpectrum (𝓞 F) → k[X]}

variable (ρ Q) in
def HasFactors : Prop := ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
  Raises 𝔓 σ (Ideal.absNorm 𝔭.asIdeal) → HasCharpolyOn (ρ σ⁻¹).val (fixedVectors ρ (𝔓.inertia Gal(Ω/F))) (Q 𝔭)

theorem HasFactors.comp {Ω' : Type} [Field Ω'] [Algebra F Ω'] (h : HasFactors ρ Q) (e : Ω' ≃ₐ[F] Ω) :
    HasFactors (ρ.comp e.autCongr.toMonoidHom) Q := by
  intro 𝔭 𝔓 σ max lies frob
  let f : 𝓞 Ω ≃ₐ[𝓞 F] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv e.symm
  have iff (σ : Gal(Ω'/F)) (q) : Raises (𝔓.comap f) (e.autCongr σ) q ↔ Raises 𝔓 σ q := f.toEquiv.forall_congr fun x => by
    rw [Ideal.mem_comap, map_sub, map_pow, show f (e.autCongr σ • x) = σ • f x from RingOfIntegers.ext (e.symm_apply_apply (σ (e.symm x)))]
    rfl
  rw [show fixedVectors (ρ.comp e.autCongr.toMonoidHom) (𝔓.inertia _) = fixedVectors ρ ((𝔓.comap f).inertia _) from Submodule.ext fun v =>
    e.autCongr.toEquiv.forall_congr fun τ => imp_congr_left (raises_one.symm.trans ((iff τ 1).symm.trans raises_one))]
  exact h 𝔭 _ (e.autCongr σ) inferInstance inferInstance ((iff σ _).2 frob)

section

variable [IsGalois F Ω]

private local instance discrete : TopologicalSpace (𝓞 Ω) := ⊥

private local instance instDiscreteTopologyRingOfIntegers : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩

private local instance instContinuousSMulAlgEquivRingOfIntegers : ContinuousSMul Gal(Ω/F) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
  Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))

private local instance instIsInvariantRingOfIntegersAlgEquiv : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) Gal(Ω/F) := ⟨fun x fixed => by
  obtain ⟨r, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω)).2 fun τ => congrArg RingOfIntegers.val (fixed τ)
  exact ⟨⟨r, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 (by rw [eq]; exact x.isIntegral_coe)⟩, RingOfIntegers.ext eq⟩⟩

theorem exists_smul_eq {𝔓 𝔓' : Ideal (𝓞 Ω)} [𝔓.IsPrime] [𝔓'.IsPrime] (h : 𝔓.LiesOver 𝔭.asIdeal) (h' : 𝔓'.LiesOver 𝔭.asIdeal) :
    ∃ γ : Gal(Ω/F), 𝔓' = γ • 𝔓 :=
  Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F) 𝔓 𝔓' (h.over.symm.trans h'.over)

variable (Ω 𝔭) in
theorem exists_frobenius : ∃ (𝔓 : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ Raises 𝔓 σ (Ideal.absNorm 𝔭.asIdeal) := by
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) 𝔭.asIdeal
  let := Ideal.Quotient.field 𝔓
  let := Ideal.Quotient.field 𝔭.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  obtain ⟨σ, e⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/F)) 𝔭.asIdeal 𝔓
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 Ω ⧸ 𝔓))
  refine ⟨𝔓, σ, max, lies, Monodromy.raises_iff.2 fun x => (DFunLike.congr_fun e (Ideal.Quotient.mk 𝔓 x)).trans ?_⟩
  exact congrArg (Ideal.Quotient.mk 𝔓 x ^ ·) Fintype.card_eq_nat_card

variable (ρ) in
theorem exists_hasFactors : ∃ Q, HasFactors ρ Q := by
  choose 𝔓 σ max lies frob using exists_frobenius (F := F) Ω
  have each (𝔭) : ∃ Q, HasCharpolyOn (ρ (σ 𝔭)⁻¹).val (fixedVectors ρ ((𝔓 𝔭).inertia _)) Q :=
    ⟨_, fun _ => mem_fixedVectors fun _ => (frob 𝔭).conj_mem, rfl⟩
  choose Q hQ using each
  refine ⟨Q, fun 𝔭 𝔓' σ' max' lies' frob' => ?_⟩
  obtain ⟨γ, rfl⟩ := exists_smul_eq (lies 𝔭) lies'
  refine hasCharpolyOn_conj (hQ 𝔭) (ρ γ) (fun v => ⟨fun hv => ?_, mem_fixedVectors fun _ => mem_inertia_smul.1⟩) fun v hv => ?_
  · have := mem_fixedVectors (g := γ⁻¹) (J := (𝔓 𝔭).inertia _) (fun τ mem => mem_inertia_smul.1 (by rwa [inv_smul_smul])) hv
    rwa [act_act, inv_mul_cancel, map_one, Units.val_one, one_mulVec] at this
  · conv_rhs => rw [← hv _ ((frob 𝔭).mul_inv_mem (raises_smul.1 frob'))]
    simp only [act_act]; group

end

private theorem modEq_of_pow_eq {m m' : ℕ} (h : ∀ y : 𝓞 F ⧸ 𝔭.asIdeal, y ^ 𝔭.residueChar ^ m = y ^ 𝔭.residueChar ^ m') :
    m ≡ m' [MOD residueDegree 𝔭] := by
  wlog le : m ≤ m' generalizing m m'
  · exact (this (fun y => (h y).symm) (by omega)).symm
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fact.mk 𝔭.residueChar_prime
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  have := charP_of_card_eq_prime_pow (Fintype.card_eq_nat_card.trans (card_residueField 𝔭))
  refine (Nat.modEq_iff_dvd' le).2 ((forall_pow_eq_self_iff (card_residueField 𝔭) _).1 fun y => iterateFrobenius_inj _ 𝔭.residueChar m ?_)
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel le, h]

variable [CharZero Ω] [IsGalois ℚ Ω] {p : Nat.Primes} {𝔔 : PrimeAbove Ω p} {φ : 𝔔.group}

theorem areOrbits (deg : HasDegree 1 φ) {g : primesAbove F {(p : ℕ)} → Gal(Ω/ℚ)} {σ : primesAbove F {(p : ℕ)} → Gal(Ω/F)}
    (lies : ∀ c, (g c • 𝔔.ideal).LiesOver c.1.asIdeal) (frob : ∀ c, Raises (g c • 𝔔.ideal) (σ c) (Ideal.absNorm c.1.asIdeal)) :
    AreOrbits (inclusion Ω F) (𝔔.ideal.inertia _) φ.val (residueDegree ·.1) g (fun c => (g c • 𝔔.ideal).inertia _) fun c => (σ c)⁻¹ := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  have pow (m : ℕ) : IsFrobeniusPow 𝔔.ideal p m (φ.val ^ m) := by simpa using (hasDegree_iff.1 deg).pow m
  have char (c : primesAbove F {(p : ℕ)}) := mem_primesAbove_singleton.1 c.2
  refine ⟨fun m τ => ?_, fun c => residueDegree_pos _, fun c a => mem_inertia_smul (σ := inclusion Ω F a), fun c => ?_, fun x => ?_,
    fun {c c' a m m'} e => ?_⟩
  · rw [← mem_inertia_smul, MulAction.mem_stabilizer_iff.1 (𝔔.group.pow_mem φ.2 m)]
  · have h := raises_smul.1 (show Raises _ (inclusion Ω F (σ c)) _ from frob c)
    rw [← pow_residueDegree, char] at h
    rw [QuotientGroup.eq, map_inv]
    convert Raises.mul_inv_mem (σ := (φ.val ^ residueDegree c.1)⁻¹) (pow _) h using 1; group
  · obtain ⟨𝔭, eq, above⟩ := exists_eq_comap (𝔓 := x • 𝔔.ideal) p.2
      (by simpa [Ideal.pointwise_smul_def] using Ideal.mem_map_of_mem (MulSemiringAction.toRingHom _ _ x) 𝔔.mem) (algebraMap (𝓞 F) _)
    let c : primesAbove F {(p : ℕ)} := ⟨𝔭, mem_primesAbove_singleton.2 above⟩
    obtain ⟨a, ha⟩ := exists_smul_eq (𝔓' := x • 𝔔.ideal) (lies c) ⟨eq⟩
    have mem : (inclusion Ω F a * g c)⁻¹ * x ∈ 𝔔.group := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, inv_smul_eq_iff, mul_smul]; exact ha)
    obtain ⟨ψ, ⟨m, hm⟩, b, hb⟩ := (Count.dense_degree 𝔔).exists_mem_open ((isOpenEmbedding_inclusion Ω F).isOpen_range.preimage
      (f := fun ψ : 𝔔.group => x * (g c * ψ.val)⁻¹) (by fun_prop)) ⟨⟨_, mem⟩, a, by dsimp only; group⟩
    refine ⟨c, m, b, QuotientGroup.eq.2 ?_⟩
    convert (hasDegree_iff.1 hm).inv_mul_mem_inertia (pow m) using 1
    rw [hb]; group
  let res (x : Gal(Ω/ℚ)) : 𝓞 F →+* 𝓞 Ω ⧸ 𝔔.ideal :=
    (Ideal.Quotient.mk _).comp ((MulSemiringAction.toRingHom _ _ x⁻¹).comp (algebraMap _ _))
  have right {j ψ} (h : IsFrobeniusPow 𝔔.ideal p j ψ) (x y) : res (x * ψ) y = res x y ^ (p : ℕ) ^ j :=
    isFrobeniusPow_iff.1 h (x⁻¹ • algebraMap _ _ y)
  have left (x y) : res (inclusion Ω F a * x) y = res x y :=
    congrArg (fun z : 𝓞 Ω => Ideal.Quotient.mk 𝔔.ideal (x⁻¹ • z)) (smul_algebraMap a⁻¹ y)
  have zero (c y) : y ∈ c.1.asIdeal ↔ res (g c) y = 0 := by
    rw [(lies c).over, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]; exact Ideal.Quotient.eq_zero_iff_mem.symm
  have eq (y) : res (g c) y ^ (p : ℕ) ^ m = res (g c') y ^ (p : ℕ) ^ m' := by
    have := right (isFrobeniusPow_zero.2 (QuotientGroup.eq.1 e)) (g c * φ.val ^ m) y
    rwa [mul_inv_cancel_left, left, right (pow _), right (pow _), pow_zero, pow_one, eq_comm] at this
  obtain rfl : c = c' := Subtype.ext (HeightOneSpectrum.ext (Ideal.ext fun y => by
    rw [zero, zero, ← pow_eq_zero_iff (pow_ne_zero m p.2.ne_zero), eq, pow_eq_zero_iff (pow_ne_zero m' p.2.ne_zero)]))
  refine ⟨rfl, modEq_of_pow_eq (Ideal.Quotient.mk_surjective.forall.2 fun y => ?_)⟩
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, zero, map_sub, map_pow, map_pow, char, eq, sub_self]

theorem HasFactors.traceOn_eq [IsAlgClosed k] (h : HasFactors ρ Q) {R : Gal(Ω/ℚ) →* GL (Fin n) k} {Φ} (induced : IsInduction (inclusion Ω F) ρ R Φ)
    (deg : HasDegree 1 φ) (j : ℕ) : traceOn (R (φ.val ^ j)).val (fixedVectors R (𝔔.ideal.inertia _)) =
      ∑ 𝔭 ∈ primesAbove F {(p : ℕ)}, residueDegree 𝔭 * powerSum (residueDegree 𝔭) (Q 𝔭).roots j := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  choose 𝔓 σ max lies frob using fun c : primesAbove F {(p : ℕ)} => exists_frobenius Ω c.1
  choose g e using fun c => exists_smul_eq_of_natCast_mem (𝔔 := 𝔓 c) p.2 𝔔.mem
    (by simpa only [mem_primesAbove_singleton.1 c.2] using residueChar_mem (lies c))
  obtain rfl := funext e
  rw [(areOrbits deg lies frob).traceOn_eq induced, ← Finset.sum_coe_sort (primesAbove F _)]
  exact Finset.sum_congr rfl fun c _ => by rw [traceOn_pow (h _ _ _ (max c) (lies c) (frob c)), powerSum]

end FontaineMazurTheory.Automorphy.Sharp
