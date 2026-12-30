import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IntegerRingTorsionBound
section ring
section gen
variable {Λ T H : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup H] [Module T H]
theorem tors_bound [IsNoetherianRing Λ] (hf : Module.Finite Λ (RestrictScalars Λ T H)) (p : Λ) :
    ∃ N : ℕ, ∀ (x : H) (k : ℕ), algebraMap Λ T (p ^ k) • x = 0 → algebraMap Λ T (p ^ N) • x = 0 := by
  letI : Module Λ H := Module.compHom H (algebraMap Λ T)
  let eq : RestrictScalars Λ T H ≃ₗ[Λ] H := { RestrictScalars.addEquiv Λ T H with map_smul' := fun _ _ => rfl }
  have : Module.Finite Λ H := Module.Finite.equiv eq
  let f : ℕ →o Submodule Λ H := ⟨fun k => LinearMap.ker ((p ^ k) • LinearMap.id), fun a b hab x hx => by
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    rw [← Nat.sub_add_cancel hab, pow_add, mul_smul, hx, smul_zero]⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance f
  refine ⟨N, fun x k hx => ?_⟩
  have h1 : x ∈ f k := hx
  have h2 : x ∈ f N := by
    rw [hN (max N k) (le_max_left _ _)]; exact f.2 (le_max_right N k) h1
  exact h2
abbrev uMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) : (Fin d → R) →ₗ[R] (Fin d → S) :=
  (Algebra.linearMap R S).compLeft (Fin d)
theorem uMap_base (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) : IsBaseChange S (uMap R S d) :=
  IsBaseChange.of_equiv (TensorProduct.piScalarRight R S S (Fin d)) fun x => by
    funext i; simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, Algebra.smul_def]
end gen
section O
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem facts (fd : FiniteDimensional ℚ_[l] E) : IsNoetherianRing (OE E) ∧ ∃ ϖ : OE E,
    maximalIdeal (OE E) = Ideal.span {ϖ} ∧ ϖ ≠ 0 ∧ DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E) := by
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, -, hl, -, hm⟩ := LocalLiftingRing.oEx l E fd
  have hmax : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o ((hm o).1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 ((hm ϖ).2 h1))
  refine ⟨hn, ϖ, hmax, fun h0 => ?_, le_antisymm (Ideal.span_le.2 ?_) fun o ho => Ideal.subset_span ⟨o, (hm o).1 ho, rfl⟩⟩
  · have a : (l : OE E) ∈ maximalIdeal (OE E) := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [hmax, h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at a
    exact LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val a)
  · rintro _ ⟨o, ho, rfl⟩; exact (hm _).2 ho
theorem isDiscreteValuationRing_coeffIntegers (fd : FiniteDimensional ℚ_[l] E) : IsDiscreteValuationRing (OE E) := by
  obtain ⟨hn, ϖ, hmax, h0, -⟩ := facts fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at e
    exact h0 e
  have key := (IsDiscreteValuationRing.TFAE (OE E) nf).out 5 1
  exact key.1 ⟨⟨ϖ, hmax⟩⟩
theorem dvd_pow (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ})
    {a : OE E} (ha : a ≠ 0) : ∃ k : ℕ, a ∣ ϖ ^ k := by
  have := isDiscreteValuationRing_coeffIntegers fd
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 hmax)
  refine ⟨n, Dvd.intro (↑u⁻¹) ?_⟩
  rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
theorem lam_pow {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ}) (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E))
    (k : ℕ) : DerivedPatching.maximalIdealExtension₂ E (OE E) ^ k = Ideal.span {ϖ ^ k} := by
  rw [hlam, hmax, Ideal.span_singleton_pow]
def integersToComplex₂ (ι : Ql l ≃+* ℂ) : OE E →+* ℂ := ι.toRingHom.comp (OE E).subtype
theorem toCx_injective (ι : Ql l ≃+* ℂ) : Function.Injective (integersToComplex₂ (E := E) ι) := fun a b h =>
  Subtype.ext (ι.injective h)
theorem flatC (fd : FiniteDimensional ℚ_[l] E) (ι : Ql l ≃+* ℂ) [Algebra (OE E) ℂ]
    (h : ∀ o, algebraMap (OE E) ℂ o = integersToComplex₂ ι o) : Module.Flat (OE E) ℂ := by
  have := isDiscreteValuationRing_coeffIntegers fd
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro z ⟨⟨a, ha⟩, hz⟩
  have h1 : algebraMap (OE E) ℂ a * z = 0 := by simpa [Algebra.smul_def] using hz
  refine (mul_eq_zero.1 h1).resolve_left fun h0 => nonZeroDivisors.ne_zero ha ?_
  rw [h] at h0
  exact toCx_injective ι (h0.trans (map_zero _).symm)
end O
end ring
section crux
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem clear1 (y : E) : ∃ s0 : ℕ, ∀ s ≥ s0, (l : Ql l) ^ s * (y : Ql l) ∈ OE E := by
  have hE : ∀ s, (l : Ql l) ^ s * (y : Ql l) ∈ E := fun s => mul_mem (pow_mem (natCast_mem E l) s) y.2
  by_cases hy : (y : Ql l) = 0
  · exact ⟨0, fun s _ => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE s, by rw [hy, mul_zero, norm_zero]; exact zero_le_one⟩⟩
  · have hpos : 0 < ‖(y : Ql l)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hy)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (LocalLiftingRing.norm_l (l := l))
    refine ⟨n, fun s hs => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE s, ?_⟩⟩
    rw [norm_mul, norm_pow]
    have h1 : ‖(l : Ql l)‖ ^ s ≤ ‖(l : Ql l)‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := l)).le hs
    calc ‖(l : Ql l)‖ ^ s * ‖(y : Ql l)‖ ≤ ‖(y : Ql l)‖⁻¹ * ‖(y : Ql l)‖ :=
          mul_le_mul_of_nonneg_right (h1.trans hn.le) (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)
theorem clearF {α : Type} (F : Finset α) (g : α → E) : ∃ s : ℕ, ∀ a ∈ F, (l : Ql l) ^ s * (g a : Ql l) ∈ OE E := by
  classical
  choose s0 hs0 using fun a => clear1 (g a)
  exact ⟨F.sup s0, fun a ha => hs0 a _ (Finset.le_sup ha)⟩
def toEl (o : OE E) : E := ⟨o, (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1⟩
theorem integersToField_smul (o : OE E) (y : Ql l) : toEl o • y = (o : Ql l) * y := Algebra.smul_def _ _
section main
variable {I H V : Type} [AddCommGroup H] [Module (MvPolynomial I (OE E)) H] [AddCommGroup V]
  [Module (MvPolynomial I ℂ) V] [Algebra (OE E) ℂ] (ι : Ql l ≃+* ℂ) (hφ : ∀ o, algebraMap (OE E) ℂ o = IntegerRingTorsionBound.integersToComplex₂ ι o)
  (β : H →+ V)
  (heq : ∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → H), ∑ i, algebraMap ℂ (MvPolynomial I ℂ) (c i) • β (x i) = 0 →
    ∃ (m' : ℕ) (A : Fin m → Fin m' → OE E) (d : Fin m' → ℂ), (∀ i, c i = ∑ k, algebraMap (OE E) ℂ (A i k) * d k) ∧
      ∀ k, ∑ i, algebraMap (OE E) (MvPolynomial I (OE E)) (A i k) • x i = 0)
include hφ heq
theorem core (π : Ql l →ₗ[E] E) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → H)
    (hc : ∑ i, algebraMap ℂ (MvPolynomial I ℂ) (c i) • β (x i) = 0) (s : ℕ)
    (hs : ∀ i, (l : Ql l) ^ s * (π (ι.symm (c i)) : Ql l) ∈ OE E) :
    ∃ s1 : ℕ, algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ s1) •
      ∑ i, algebraMap (OE E) (MvPolynomial I (OE E)) ⟨_, hs i⟩ • x i = 0 := by
  obtain ⟨m', A, d, hA, hx⟩ := heq m c x hc
  obtain ⟨s1, hs1⟩ := clearF (Finset.univ : Finset (Fin m')) (fun k => π (ι.symm (d k)))
  refine ⟨s1, ?_⟩
  let δ : Fin m' → OE E := fun k => ⟨_, hs1 k (Finset.mem_univ k)⟩
  have key : ∀ i, (l : OE E) ^ s1 * ⟨_, hs i⟩ = (l : OE E) ^ s * ∑ k, A i k * δ k := by
    intro i
    apply Subtype.ext
    have e1 : ι.symm (c i) = ∑ k, (A i k : Ql l) * ι.symm (d k) := by
      rw [hA i, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hφ]
      simp [IntegerRingTorsionBound.integersToComplex₂]
    have e2 : (π (ι.symm (c i)) : Ql l) = ∑ k, (A i k : Ql l) * π (ι.symm (d k)) := by
      rw [e1, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integersToField_smul, map_smul, smul_eq_mul, IntermediateField.coe_mul]
      rfl
    have e4 : ∀ k, ((δ k : OE E) : Ql l) = (l : Ql l) ^ s1 * π (ι.symm (d k)) := fun k => rfl
    push_cast
    simp only [e4]
    rw [e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  calc algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ s1) •
        ∑ i, algebraMap (OE E) (MvPolynomial I (OE E)) ⟨_, hs i⟩ • x i
      = ∑ i, ∑ k, algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ s * δ k) •
          algebraMap (OE E) (MvPolynomial I (OE E)) (A i k) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_smul, ← map_mul, key i, Finset.mul_sum, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_smul, ← map_mul]
        congr 2
        ring
    _ = ∑ k, algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ s * δ k) •
          ∑ i, algebraMap (OE E) (MvPolynomial I (OE E)) (A i k) • x i := by
        rw [Finset.sum_comm]; simp_rw [Finset.smul_sum]
    _ = 0 := by simp only [hx, smul_zero, Finset.sum_const_zero]
theorem aeval_complex_eq_zero_of_smul_eq_zero (N : ℕ)
    (hN : ∀ (x : H) (k : ℕ), algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ k) • x = 0 →
      algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ N) • x = 0)
    (hsemi : ∀ (f : MvPolynomial I (OE E)) x, β (f • x) = MvPolynomial.map (algebraMap (OE E) ℂ) f • β x)
    (θ : I → Ql l) (hθ : ∀ f : MvPolynomial I (OE E), (∀ x : H, f • x = 0) → MvPolynomial.aeval θ f = 0)
    (t : MvPolynomial I ℂ) (ht : ∀ x : H, t • β x = 0) : MvPolynomial.aeval (fun i => ι (θ i)) t = 0 := by
  classical
  let F := t.support
  let e := F.equivFin
  let m := F.card
  let μ : Fin m → (I →₀ ℕ) := fun i => (e.symm i).1
  let c : Fin m → ℂ := fun i => t.coeff (μ i)
  have hsumF : ∀ {M : Type} [AddCommMonoid M] (g : (I →₀ ℕ) → M), ∑ ν ∈ F, g ν = ∑ i, g (μ i) := fun g => by
    rw [← Finset.sum_coe_sort F, ← e.symm.sum_comp]
  have hrel : ∀ x : H, ∑ i, algebraMap ℂ (MvPolynomial I ℂ) (c i) • β ((MvPolynomial.monomial (μ i) (1 : OE E) : MvPolynomial I (OE E)) • x) = 0 := by
    intro x
    have h0 := ht x
    conv_lhs at h0 => rw [t.as_sum]
    rw [Finset.sum_smul, hsumF] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [hsemi, MvPolynomial.map_monomial, map_one, ← mul_smul, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial,
      mul_one]
  let b := Module.Basis.ofVectorSpace E (Ql l)
  let thp : (I →₀ ℕ) → Ql l := fun ν => MvPolynomial.aeval θ (MvPolynomial.monomial ν (1 : OE E))
  have hA : ∀ k, ∑ i, (b.coord k (ι.symm (c i)) : Ql l) * thp (μ i) = 0 := by
    intro k
    obtain ⟨s, hs⟩ := clearF Finset.univ (fun i => b.coord k (ι.symm (c i)))
    let a : Fin m → OE E := fun i => ⟨_, hs i (Finset.mem_univ i)⟩
    let f : MvPolynomial I (OE E) := ∑ i, MvPolynomial.monomial (μ i) (a i)
    have hf : ∀ x : H, f • x = ∑ i, algebraMap (OE E) (MvPolynomial I (OE E)) (a i) •
        ((MvPolynomial.monomial (μ i) (1 : OE E) : MvPolynomial I (OE E)) • x) := fun x => by
      simp only [f, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    have hkill : ∀ x : H, (algebraMap (OE E) (MvPolynomial I (OE E)) ((l : OE E) ^ N) * f) • x = 0 := fun x => by
      rw [mul_smul]
      obtain ⟨s1, hs1⟩ := core ι hφ β heq (b.coord k) m c (fun i => (MvPolynomial.monomial (μ i) (1 : OE E) : MvPolynomial I (OE E)) • x) (hrel x) s
        (fun i => hs i (Finset.mem_univ i))
      refine hN _ s1 ?_
      rw [hf]; exact hs1
    have h1 := hθ _ hkill
    rw [map_mul, AlgHom.commutes] at h1
    have hl : algebraMap (OE E) (Ql l) ((l : OE E) ^ N) ≠ 0 := by
      rw [map_pow, map_natCast]; exact pow_ne_zero _ LocalLiftingRing.l_ne
    have h2 := (mul_eq_zero.1 h1).resolve_left hl
    have h3 : MvPolynomial.aeval θ f = ∑ i, (l : Ql l) ^ s * ((b.coord k (ι.symm (c i)) : Ql l) * thp (μ i)) := by
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show MvPolynomial.monomial (μ i) (a i) = MvPolynomial.C (a i) * MvPolynomial.monomial (μ i) 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C, ← mul_assoc]
      rfl
    rw [h3, ← Finset.mul_sum] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ LocalLiftingRing.l_ne)
  let Sf := Finset.univ.biUnion (fun i => (b.repr (ι.symm (c i))).support)
  have hexp : ∀ i, ι.symm (c i) = ∑ k ∈ Sf, (b.coord k (ι.symm (c i)) : Ql l) * b k := fun i => by
    conv_lhs => rw [← b.linearCombination_repr (ι.symm (c i))]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (ι.symm (c i))).support) (Finset.mem_univ i))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Module.Basis.coord_apply, Algebra.smul_def]; rfl
    · intro k _; exact zero_smul _ _
  have hkey : ∑ i, ι.symm (c i) * thp (μ i) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [hexp i, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have e : ∑ i, (b.coord k (ι.symm (c i)) : Ql l) * b k * thp (μ i) =
        b k * ∑ i, (b.coord k (ι.symm (c i)) : Ql l) * thp (μ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hA k, mul_zero]
  have hev : ∀ ν, MvPolynomial.aeval (fun i => ι (θ i)) (MvPolynomial.monomial ν (1 : ℂ)) = ι (thp ν) := by
    intro ν
    simp [thp, MvPolynomial.aeval_monomial, map_finsuppProd]
  calc MvPolynomial.aeval (fun i => ι (θ i)) t = ∑ ν ∈ F, t.coeff ν * ι (thp ν) := by
        conv_lhs => rw [t.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [show MvPolynomial.monomial ν (t.coeff ν) = MvPolynomial.C (t.coeff ν) * MvPolynomial.monomial ν 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C, hev]
        rfl
    _ = ∑ i, c i * ι (thp (μ i)) := hsumF _
    _ = ι (∑ i, ι.symm (c i) * thp (μ i)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, RingEquiv.apply_symm_apply]
    _ = 0 := by rw [hkey, map_zero]
end main
end crux
section eig
theorem eig_ext {I M : Type} [AddCommGroup M] [Module (MvPolynomial I ℂ) M] (ψ : I → ℂ) (y : M)
    (h : ∀ i, (MvPolynomial.X i : MvPolynomial I ℂ) • y = (MvPolynomial.C (ψ i) : MvPolynomial I ℂ) • y)
    (g : MvPolynomial I ℂ) : g • y = (MvPolynomial.C (MvPolynomial.aeval ψ g) : MvPolynomial I ℂ) • y := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
  | mul_X p i hp =>
    rw [mul_smul, h, ← mul_smul, mul_comm, mul_smul, hp, map_mul, MvPolynomial.aeval_X,
      mul_comm (MvPolynomial.aeval ψ p), MvPolynomial.C_mul, mul_smul]
theorem aeval_map {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type} [Algebra (OE E) ℂ] (ι : Ql l ≃+* ℂ)
    (hφ : ∀ o, algebraMap (OE E) ℂ o = IntegerRingTorsionBound.integersToComplex₂ ι o) (θ : I → Ql l) (f : MvPolynomial I (OE E)) :
    MvPolynomial.aeval (fun i => ι (θ i)) (MvPolynomial.map (algebraMap (OE E) ℂ) f) = ι (MvPolynomial.aeval θ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [hφ, IntegerRingTorsionBound.integersToComplex₂]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X,
      map_mul]
theorem module_finite_complex_of_baseChange {Λ I H V : Type} [CommRing Λ] [Algebra Λ ℂ] [AddCommGroup H] [Module (MvPolynomial I Λ) H]
    [AddCommGroup V] [Module (MvPolynomial I ℂ) V] [Module ℂ V] [IsScalarTower ℂ (MvPolynomial I ℂ) V] (β : H →+ V)
    (hsemi : ∀ (f : MvPolynomial I Λ) x, β (f • x) = MvPolynomial.map (algebraMap Λ ℂ) f • β x)
    (hspan : ∀ y : V, ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → H),
      y = ∑ i, algebraMap ℂ (MvPolynomial I ℂ) (c i) • β (x i))
    (hfin : Module.Finite Λ (RestrictScalars Λ (MvPolynomial I Λ) H)) : Module.Finite ℂ V := by
  classical
  letI : Module Λ H := Module.compHom H (algebraMap Λ (MvPolynomial I Λ))
  let eq : RestrictScalars Λ (MvPolynomial I Λ) H ≃ₗ[Λ] H :=
    { RestrictScalars.addEquiv Λ (MvPolynomial I Λ) H with map_smul' := fun _ _ => rfl }
  have : Module.Finite Λ H := Module.Finite.equiv eq
  obtain ⟨s, hs⟩ := this.fg_top
  have hmem : ∀ x : H, β x ∈ Submodule.span ℂ (β '' (s : Set H)) := fun x => by
    have hx : x ∈ Submodule.span Λ (s : Set H) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have e : β (r • x) = algebraMap Λ ℂ r • β x := by
        show β (algebraMap Λ (MvPolynomial I Λ) r • x) = _
        rw [hsemi, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
      rw [e]; exact Submodule.smul_mem _ _ hx
  refine ⟨⟨s.image β, eq_top_iff.2 fun y _ => ?_⟩⟩
  obtain ⟨m, c, x, rfl⟩ := hspan y
  rw [Finset.coe_image]
  exact Submodule.sum_mem _ fun i _ => by rw [algebraMap_smul]; exact Submodule.smul_mem _ _ (hmem (x i))
end eig
end IntegerRingTorsionBound
end IntegralDuality
end
end
section
open CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CoefficientCohomologyEigenclass
section iso
section iso
variable {Λ T 𝒢 Γ N N' : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [AddCommGroup N]
  [Module Λ N] [AddCommGroup N'] [Module Λ N'] {L : Level Λ 𝒢}
def coefIso (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N) (ρ' : Representation Λ Γ N') (φ : N ≃ₗ[Λ] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ≅ coefficientModule a ρ' ι where
  hom := PrimePowerCoefficientShortExact.fnHom a ι ρ ρ' φ.toLinearMap hφ
  inv := PrimePowerCoefficientShortExact.fnHom a ι ρ' ρ φ.symm.toLinearMap (fun γ x => by
    apply φ.injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hφ])
  hom_inv_id := by
    apply Rep.hom_ext
    ext F
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun g => ?_
    show φ.symm (φ (F.val g)) = F.val g
    simp
  inv_hom_id := by
    apply Rep.hom_ext
    ext F
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N') fun g => ?_
    show φ (φ.symm (F.val g)) = F.val g
    simp
def cohIso (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N) (ρ' : Representation Λ Γ N') (φ : N ≃ₗ[Λ] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) (j : ℕ) : coefficientCohomology a ρ ι j ≃ₗ[T] coefficientCohomology a ρ' ι j :=
  ((groupCohomology.functor T Γ j).mapIso (coefIso a ι ρ ρ' φ hφ)).toLinearEquiv
theorem kills_iff {M M' : Type} [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] (e : M ≃ₗ[T] M') (f : T) :
    (∀ x : M, f • x = 0) ↔ ∀ x : M', f • x = 0 := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · rw [← e.apply_symm_apply x, ← map_smul, h, map_zero]
  · apply e.injective; rw [map_smul, h, map_zero]
end iso
section quot
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ}
abbrev vectorReductionModPow (E : Cf l) (d k : ℕ) : (Fin d → OE E) →ₗ[OE E] (Fin d → NormFunctor.IntegersModMaximalPow E k) :=
  (Algebra.linearMap (OE E) (NormFunctor.IntegersModMaximalPow E k)).compLeft (Fin d)
theorem vectorReductionModPow_surjective (k : ℕ) : Function.Surjective (vectorReductionModPow E d k) := fun v => by
  choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
  exact ⟨w, funext fun i => hw i⟩
theorem ker_vectorReductionModPow {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ})
    (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E)) (k : ℕ) :
    LinearMap.ker (vectorReductionModPow E d k) = PrimePowerCoefficientShortExact.pk ϖ k (Fin d → OE E) := by
  ext v
  rw [LinearMap.mem_ker, PrimePowerCoefficientShortExact.mem_powSmul_iff]
  constructor
  · intro h
    have : ∀ i, ∃ w, v i = ϖ ^ k * w := fun i => by
      have hi := congrFun h i
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply, Pi.zero_apply] at hi
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, IntegerRingTorsionBound.lam_pow hmax hlam,
        Ideal.mem_span_singleton'] at hi
      obtain ⟨w, hw⟩ := hi
      exact ⟨w, by rw [← hw, mul_comm]⟩
    choose w hw using this
    exact ⟨w, funext fun i => by simp [hw i]⟩
  · rintro ⟨w, rfl⟩
    funext i
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, IntegerRingTorsionBound.lam_pow hmax hlam]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
def quotientUniformizerPowEquiv {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ}) (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E))
    (k : ℕ) : ((Fin d → OE E) ⧸ PrimePowerCoefficientShortExact.pk ϖ k (Fin d → OE E)) ≃ₗ[OE E] (Fin d → NormFunctor.IntegersModMaximalPow E k) :=
  (Submodule.quotEquivOfEq _ _ (ker_vectorReductionModPow hmax hlam k).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (vectorReductionModPow_surjective k))
theorem quotientUniformizerPowEquiv_mk {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ})
    (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E)) (k : ℕ) (v : Fin d → OE E) :
    quotientUniformizerPowEquiv hmax hlam k (Submodule.Quotient.mk v) = vectorReductionModPow E d k v := rfl
theorem quotientUniformizerPowEquiv_equivariant {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ})
    (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E)) (k : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (γ : Γ) x :
    quotientUniformizerPowEquiv hmax hlam k (PrimePowerCoefficientShortExact.powQuotientRepresentation (NormFunctor.latticeRepBaseChange W (OE E)) ϖ k γ x) = NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E k) γ (quotientUniformizerPowEquiv hmax hlam k x) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  show vectorReductionModPow E d k (NormFunctor.latticeRepBaseChange W (OE E) γ v) = NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E k) γ (vectorReductionModPow E d k v)
  funext i
  simp [NormFunctor.latticeRepBaseChange, Matrix.mulVec, dotProduct, Matrix.map_apply]
end quot
end iso
section les
open PrimePowerCoefficientShortExact
open PrimePowerCoefficientShortExact
variable {Λ T 𝒢 Γ N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module Λ N]
  {K : Subgroup 𝒢} (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ)
  (hp : ∀ v : N, p • v = 0 → v = 0)
include hp
theorem delta_tors (j : ℕ) (x : groupCohomology (primePowerCoefficientShortComplex a ρ ι p k).X₃ j) :
    algebraMap Λ T (p ^ k) • (groupCohomology.δ (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) j (j + 1) rfl).hom x = 0 := by
  have hz := (groupCohomology.mapShortComplex₁ (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) (rfl : j + 1 = j + 1)).zero
  have := congrArg (fun φ => φ.hom x) hz
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at this
  exact (PrimePowerDivisibilityTorsion.map_sc (coefficientModule a ρ ι) (algebraMap Λ T (p ^ k)) (j + 1) _).symm.trans this
theorem kill_quot (j : ℕ) (f : T) (hf : ∀ x : coefficientCohomology a ρ ι j, f • x = 0) (n : ℕ)
    (hn : ∀ y : coefficientCohomology a ρ ι (j + 1), algebraMap Λ T (p ^ k) • y = 0 → algebraMap Λ T (p ^ n) • y = 0) :
    ∀ x : groupCohomology (primePowerCoefficientShortComplex a ρ ι p k).X₃ j, (f * algebraMap Λ T (p ^ n)) • x = 0 := by
  intro x
  have hX := primePowerCoefficientShortComplex_shortExact a ρ ι p k hp
  have h1 : (groupCohomology.δ hX j (j + 1) rfl).hom (algebraMap Λ T (p ^ n) • x) = 0 := by
    rw [map_smul]; exact hn _ (delta_tors a ρ ι p k hp j x)
  have ex := groupCohomology.mapShortComplex₃_exact hX (rfl : j + 1 = j + 1)
  rw [ShortComplex.moduleCat_exact_iff] at ex
  obtain ⟨z, hz⟩ := ex _ h1
  let g := (groupCohomology.map (A := (primePowerCoefficientShortComplex a ρ ι p k).X₂) (B := (primePowerCoefficientShortComplex a ρ ι p k).X₃) (MonoidHom.id Γ)
    (primePowerCoefficientShortComplex a ρ ι p k).g j).hom
  let z' : groupCohomology (primePowerCoefficientShortComplex a ρ ι p k).X₂ j := z
  have hz' : g z' = algebraMap Λ T (p ^ n) • x := hz
  calc (f * algebraMap Λ T (p ^ n)) • x = f • (algebraMap Λ T (p ^ n) • x) := mul_smul _ _ _
    _ = f • g z' := by rw [hz']
    _ = g (f • z') := (g.map_smul f z').symm
    _ = 0 := by rw [show f • z' = 0 from hf z', map_zero]
end les
section chg
variable {𝒢 : Type} [Group 𝒢]
theorem transl_opS {S N : Type} [CommRing S] [AddCommGroup N] [Module S N] (X : Multiset 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N (NormFunctor.opS S X) f g = (X.map fun x => f (g * x)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons b X ih =>
    rw [show NormFunctor.opS S (b ::ₘ X) = MonoidAlgebra.single b 1 + NormFunctor.opS S X by simp [NormFunctor.opS], map_add,
      LinearMap.add_apply, Pi.add_apply, ArithmeticGroupCohomology.transl_single, one_smul, ih, Multiset.map_cons, Multiset.sum_cons]
variable {Λ Λ' Γ I : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [Group Γ] {K : Subgroup 𝒢}
  (a : (Level.triv Λ K).Act (MvPolynomial I Λ)) (a' : (Level.triv Λ' K).Act (MvPolynomial I Λ')) (d : ℕ)
def bMap : ArithmeticGroupCohomology.Fn a (Fin d → Λ) →+ ArithmeticGroupCohomology.Fn a' (Fin d → Λ') where
  toFun F := ⟨fun g => IntegerRingTorsionBound.uMap Λ Λ' d (F.val g), fun k g => by
    show _ = ((Level.triv Λ' K).χ k).val • _
    rw [PrimePowerCoefficientShortExact.chi_one, one_smul]; exact congrArg _ (PrimePowerCoefficientShortExact.triv_val F k g)⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero (IntegerRingTorsionBound.uMap Λ Λ' d)
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add (IntegerRingTorsionBound.uMap Λ Λ' d) _ _
theorem bMap_val (F : ArithmeticGroupCohomology.Fn a (Fin d → Λ)) (g : 𝒢) : (bMap a a' d F).val g = IntegerRingTorsionBound.uMap Λ Λ' d (F.val g) := rfl
variable {X : I → Multiset 𝒢} (hs : NormFunctor.IsSys a X) (hs' : ∀ i, a'.op (MvPolynomial.X i) = NormFunctor.opS Λ' (X i))
include hs hs'
theorem bMap_X (i : I) (F : ArithmeticGroupCohomology.Fn a (Fin d → Λ)) :
    bMap a a' d ((MvPolynomial.X i : MvPolynomial I Λ) • F) = (MvPolynomial.X i : MvPolynomial I Λ') • bMap a a' d F := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  have hc : ArithmeticGroupCohomology.transl (Fin d → Λ) (a.op (MvPolynomial.X i)) F.val = ArithmeticGroupCohomology.transl (Fin d → Λ) (NormFunctor.opS Λ (X i)) F.val :=
    ArithmeticGroupCohomology.Level.Act.congr _ (hs i) F.2
  rw [bMap_val, ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val, hc, hs', transl_opS, transl_opS,
    map_multiset_sum, Multiset.map_map]
  rfl
theorem bMap_C (o : Λ) (F : ArithmeticGroupCohomology.Fn a (Fin d → Λ)) :
    bMap a a' d ((MvPolynomial.C o : MvPolynomial I Λ) • F) =
      (MvPolynomial.C (algebraMap Λ Λ' o) : MvPolynomial I Λ') • bMap a a' d F := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, bMap_val, PrimePowerCoefficientShortExact.smul_val, PrimePowerCoefficientShortExact.smul_val, bMap_val]
  funext j
  simp [Algebra.smul_def]
theorem b_smul (f : MvPolynomial I Λ) (F : ArithmeticGroupCohomology.Fn a (Fin d → Λ)) :
    bMap a a' d (f • F) = MvPolynomial.map (algebraMap Λ Λ') f • bMap a a' d F := by
  induction f using MvPolynomial.induction_on generalizing F with
  | C c => rw [MvPolynomial.map_C]; exact bMap_C a a' d hs hs' c F
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | mul_X p i hp => rw [mul_smul, hp, bMap_X a a' d hs hs', map_mul, MvPolynomial.map_X, mul_smul]
omit hs hs'
def matrixRepBaseChange₂ (W : Γ →* Matrix (Fin d) (Fin d) Λ) : Γ →* Matrix (Fin d) (Fin d) Λ' :=
  (RingHom.mapMatrix (algebraMap Λ Λ')).toMonoidHom.comp W
theorem u_eqv (W : Γ →* Matrix (Fin d) (Fin d) Λ) (γ : Γ) (v : Fin d → Λ) :
    IntegerRingTorsionBound.uMap Λ Λ' d (NormFunctor.latticeRepBaseChange W Λ γ v) = NormFunctor.latticeRepBaseChange (matrixRepBaseChange₂ (Λ' := Λ') d W) Λ' γ (IntegerRingTorsionBound.uMap Λ Λ' d v) := by
  funext i
  simp [NormFunctor.latticeRepBaseChange, matrixRepBaseChange₂, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
theorem b_eqv (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) Λ) (γ : Γ) (F : ArithmeticGroupCohomology.Fn a (Fin d → Λ)) :
    bMap a a' d (AutomorphicCohomology.coefficientRepresentation a (NormFunctor.latticeRepBaseChange W Λ) ι γ F) = AutomorphicCohomology.coefficientRepresentation a' (NormFunctor.latticeRepBaseChange (matrixRepBaseChange₂ (Λ' := Λ') d W) Λ') ι γ (bMap a a' d F) :=
  ArithmeticGroupCohomology.Fn.ext fun g => u_eqv d W γ _
include hs hs'
theorem beta (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) Λ) (j : ℕ) :
    ∃ β : coefficientCohomology a (NormFunctor.latticeRepBaseChange W Λ) ι j →+ coefficientCohomology a' (NormFunctor.latticeRepBaseChange (matrixRepBaseChange₂ (Λ' := Λ') d W) Λ') ι j,
      IsInducedCohomologyMap a a' (NormFunctor.latticeRepBaseChange W Λ) (NormFunctor.latticeRepBaseChange (matrixRepBaseChange₂ (Λ' := Λ') d W) Λ') ι (IntegerRingTorsionBound.uMap Λ Λ' d).toAddMonoidHom j β ∧
      ∀ (f : MvPolynomial I Λ) x, β (f • x) = MvPolynomial.map (algebraMap Λ Λ') f • β x := by
  obtain ⟨β, hβ, hsm, -⟩ := ArithmeticGroupCohomology.semiMap _ _ Γ Γ (MonoidHom.id Γ) (coefficientModule a (NormFunctor.latticeRepBaseChange W Λ) ι)
    (coefficientModule a' (NormFunctor.latticeRepBaseChange (matrixRepBaseChange₂ (Λ' := Λ') d W) Λ') ι) (bMap a a' d) j (fun γ F => b_eqv a a' d ι W γ F)
  refine ⟨β, fun b hb => ?_, fun f x => hsm _ f (fun F => b_smul a a' d hs hs' f F) x⟩
  have : b = bMap a a' d := AddMonoidHom.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hb F g
  rw [this]; exact hβ
end chg
section eig
theorem eigen {K T M : Type} [Field K] [CommRing T] [Algebra K T] [AddCommGroup M] [Module T M] [Module K M]
    [IsScalarTower K T M] [Module.Finite K M] (ψ : T →ₐ[K] K)
    (hann : ∀ t : T, (∀ z : M, t • z = 0) → ψ t = 0) : ∃ z : M, z ≠ 0 ∧ ∀ t : T, t • z = ψ t • z := by
  classical
  let J := Module.annihilator T M
  let _ : Module (T ⧸ J) M := Module.quotientAnnihilator
  have hsm : ∀ (t : T) (z : M), (Ideal.Quotient.mk J t) • z = t • z := fun t z => rfl
  have hscal : IsScalarTower K (T ⧸ J) M := IsScalarTower.of_algebraMap_smul fun k z => by
    rw [← Ideal.Quotient.mk_algebraMap, hsm, algebraMap_smul]
  have hz0 : ∀ r : T ⧸ J, (∀ z : M, r • z = 0) → r = 0 := fun r hr => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Module.mem_annihilator.2 fun z => (hsm t z).symm.trans (hr z))
  have hc : ∀ (r : T ⧸ J) (k : K) (z : M), r • k • z = k • r • z := fun r k z => by
    rw [← algebraMap_smul (T ⧸ J) k z, ← algebraMap_smul (T ⧸ J) k (r • z), smul_smul, smul_smul, mul_comm]
  let act : (T ⧸ J) → Module.End K M := fun r =>
    { toFun := fun z => r • z, map_add' := smul_add r, map_smul' := fun k z => hc r k z }
  let φ : (T ⧸ J) →ₗ[K] Module.End K M :=
    { toFun := act
      map_add' := fun r s => LinearMap.ext fun z => add_smul r s z
      map_smul' := fun k r => LinearMap.ext fun z => by
        show (k • r) • z = k • (r • z)
        rw [smul_assoc] }
  have hφ : Function.Injective φ := fun r s h => by
    rw [← sub_eq_zero]
    exact hz0 _ fun z => by rw [sub_smul, sub_eq_zero]; exact LinearMap.congr_fun h z
  have : Module.Finite K (T ⧸ J) := Module.Finite.of_injective φ hφ
  have : IsNoetherianRing (T ⧸ J) := isNoetherian_of_tower K inferInstance
  have : IsArtinianRing (T ⧸ J) := IsArtinianRing.of_finite K (T ⧸ J)
  have : Module.Finite (T ⧸ J) M := Module.Finite.of_restrictScalars_finite K (T ⧸ J) M
  let ψb : T ⧸ J →+* K := Ideal.Quotient.lift J ψ.toRingHom fun t ht =>
    hann t fun z => Module.mem_annihilator.1 ht z
  have hψb : ∀ t, ψb (Ideal.Quotient.mk J t) = ψ t := fun t => rfl
  let 𝔪 := RingHom.ker ψb
  have hpr : 𝔪.IsPrime := RingHom.ker_isPrime ψb
  have hne : 𝔪 ≠ ⊤ := fun h => by
    have : (1 : T ⧸ J) ∈ 𝔪 := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
  have hann0 : Module.annihilator (T ⧸ J) M = ⊥ := eq_bot_iff.2 fun r hr =>
    (hz0 r fun z => Module.mem_annihilator.1 hr z) ▸ Submodule.zero_mem _
  have hmin : 𝔪 ∈ (Module.annihilator (T ⧸ J) M).minimalPrimes := by
    rw [hann0]
    refine ⟨⟨hpr, bot_le⟩, fun q hq hle => ?_⟩
    have := hq.1
    have hmax : q.IsMaximal := inferInstance
    exact (hmax.eq_of_le hne hle).ge
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes (T ⧸ J) M hmin
  obtain ⟨-, x, hx⟩ := (Submodule.isAssociatedPrime_iff (N := (⊥ : Submodule (T ⧸ J) M))).1 hass
  have hmem : ∀ r, r ∈ 𝔪 ↔ r • x = 0 := fun r => by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
  refine ⟨x, fun h0 => hne (eq_top_iff.2 fun r _ => (hmem r).2 (by rw [h0, smul_zero])), fun t => ?_⟩
  have h1 : Ideal.Quotient.mk J (t - algebraMap K T (ψ t)) ∈ 𝔪 := by
    rw [RingHom.mem_ker, hψb, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have h2 := (hmem _).1 h1
  rw [hsm, sub_smul, algebraMap_smul, sub_eq_zero] at h2
  exact h2
end eig
end CoefficientCohomologyEigenclass
end IntegralDuality
end
end
