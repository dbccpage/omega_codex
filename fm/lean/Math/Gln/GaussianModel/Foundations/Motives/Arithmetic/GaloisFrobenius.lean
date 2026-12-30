import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Filter Function Topology
open scoped Pointwise
variable {p : ℕ} {σ τ : GalQ}

instance Qbar.countable : Countable Qbar :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)

theorem GalQ.isOpen_apply (x y : Qbar) : IsOpen {σ : GalQ | σ x = y} := isOpen_iff_mem_nhds.2 fun σ h =>
  mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (continuous_const_mul σ⁻¹)).mem_nhds (by simp))
    fun τ k => by simpa [AlgEquiv.symm_apply_eq, show σ x = y from h] using k

instance GalQ.secondCountable : SecondCountableTopology GalQ := by
  let _ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have c : Continuous fun σ : GalQ => ⇑σ := continuous_pi fun x => continuous_discrete_rng.2 (GalQ.isOpen_apply x)
  exact (c.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology

instance GalQ.metrizable : TopologicalSpace.MetrizableSpace GalQ := inferInstance

namespace Arithmetic

theorem exists_int_of_fixed {x : Qbar} (i : IsIntegral ℤ x) (h : ∀ g : GalQ, g x = x) : ∃ n : ℤ, n = x := by
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 i)
  exact ⟨n, by simp⟩

theorem exists_comp_eq {k : Type} [CommRing k] [IsDomain k] {H : Subgroup GalQ} (c : IsClosed (H : Set GalQ)) {φ ψ : 𝓞 Qbar →+* k}
    (hφ : Surjective φ) (hψ : Surjective ψ) (h : ∀ x, (∀ g ∈ H, g • x = x) → φ x = ψ x) : ∃ g ∈ H, ∀ x, φ (g • x) = ψ x := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x; exact Set.ext fun _ => RingOfIntegers.ext_iff
  let A := FixedPoints.subring (𝓞 Qbar) H
  have : SMulCommClass H A (𝓞 Qbar) := ⟨fun g a x => (smul_mul' g a.1 x).trans (congrArg (· * _) (a.2 g))⟩
  have : Algebra.IsInvariant A (𝓞 Qbar) H := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have e (a : A) : φ a = ψ a := h _ fun g m => a.2 ⟨g, m⟩
  have := RingHom.ker_isPrime φ
  have := RingHom.ker_isPrime ψ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) (RingHom.ker φ) (RingHom.ker ψ)
    (Ideal.ext fun a => iff_of_eq (congrArg (· = 0) (e a)))
  let χ := ψ.comp (MulSemiringAction.toRingHom H _ g)
  have K : RingHom.ker φ = RingHom.ker χ := Ideal.ext fun x => by
    change _ ↔ g • x ∈ RingHom.ker ψ
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  let l := ((Ideal.quotEquivOfEq K).trans (χ.quotientKerEquivOfSurjective (hψ.comp (MulAction.surjective g)))).trans
    (φ.quotientKerEquivOfSurjective hφ).symm
  have hl (x y) : l (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y ↔ ψ (g • x) = φ y := (φ.quotientKerEquivOfSurjective hφ).symm_apply_eq
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) ((RingHom.ker φ).under A) (RingHom.ker φ)
    { l with commutes' := Quotient.ind fun a => (hl a a).2 (by rw [a.2 g, e]) }
  refine ⟨_, (s.1 * g⁻¹).2, fun x => ?_⟩
  have := (hl (g⁻¹ • x) (s.1 • g⁻¹ • x)).1 (DFunLike.congr_fun hs (Ideal.Quotient.mk _ (g⁻¹ • x))).symm
  rw [smul_inv_smul, ← mul_smul] at this
  exact this.symm

theorem exists_above (hp : p.Prime) : ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 := by
  have := Fact.mk hp
  obtain ⟨𝔭, h, k⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) (Ideal.span {(p : ℤ)})
  exact ⟨𝔭, h, by simpa using k.over.le (Ideal.mem_span_singleton_self _)⟩

theorem liesOver {R : Type*} [CommRing R] (hp : p.Prime) {𝔭 : Ideal R} [h : 𝔭.IsPrime] (m : (p : R) ∈ 𝔭) : 𝔭.LiesOver (.span {(p : ℤ)}) :=
  (Ideal.liesOver_span_iff h.ne_top (Nat.prime_iff_prime_int.1 hp)).2 (by simpa)

theorem exists_pow_hom (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (k : ℕ) :
    ∃ ψ : 𝓞 Qbar →+* 𝓞 Qbar ⧸ 𝔭, Surjective ψ ∧ ∀ x, ψ x = Ideal.Quotient.mk 𝔭 (x ^ p ^ k) := by
  have := Fact.mk hp
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  refine ⟨(iterateFrobenius _ p k).comp (Ideal.Quotient.mk 𝔭), Ideal.Quotient.mk_surjective.forall.2 fun x => ?_, fun _ => rfl⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x : Qbar) (pow_pos hp.pos k)
  let z : 𝓞 Qbar := ⟨y, .of_pow (pow_pos hp.pos k) (e ▸ x.2)⟩
  exact ⟨z, congrArg (Ideal.Quotient.mk 𝔭) (RingOfIntegers.ext e : z ^ p ^ k = x)⟩

theorem exists_smul_eq {k : Type} [CommRing k] [IsDomain k] {φ ψ : 𝓞 Qbar →+* k} (hφ : Surjective φ) (hψ : Surjective ψ) :
    ∃ g : GalQ, ∀ x, φ (g • x) = ψ x := by
  refine (exists_comp_eq (H := ⊤) isClosed_univ hφ hψ fun x h => ?_).imp fun _ => And.right
  obtain ⟨n, e⟩ := exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g trivial)
  simp [← show (n : 𝓞 Qbar) = x from RingOfIntegers.ext e]

theorem exists_frobenius_at (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ σ : GalQ, ∀ x, σ • x - x ^ p ∈ 𝔭 := by
  obtain ⟨ψ, s, e⟩ := exists_pow_hom hp m 1
  simpa only [e, pow_one, Ideal.Quotient.eq] using exists_smul_eq Ideal.Quotient.mk_surjective s

theorem exists_smul_prime (hp : p.Prime) {𝔭 𝔮 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] [𝔮.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (n : (p : 𝓞 Qbar) ∈ 𝔮) :
    ∃ g : GalQ, 𝔮 = g • 𝔭 := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x; exact Set.ext fun _ => RingOfIntegers.ext_iff
  have : Algebra.IsInvariant ℤ (𝓞 Qbar) GalQ :=
    ⟨fun x h => (exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g)).imp fun _ e => RingOfIntegers.ext e⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) _ _ ((liesOver hp m).over.symm.trans (liesOver hp n).over)

theorem conj_mem {𝔭 : Ideal (𝓞 Qbar)} {n : ℕ} (h : ∀ x, σ • x - x ^ n ∈ 𝔭) (g : GalQ) (x) : (g * σ * g⁻¹) • x - x ^ n ∈ g • 𝔭 := by
  simpa only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, inv_smul_smul, smul_pow'] using h (g⁻¹ • x)

theorem natCast_mem_smul {𝔭 : Ideal (𝓞 Qbar)} (h : (p : 𝓞 Qbar) ∈ 𝔭) (g : GalQ) : (p : 𝓞 Qbar) ∈ g • 𝔭 :=
  map_natCast (MulSemiringAction.toRingHom _ (𝓞 Qbar) g) p ▸ Ideal.smul_mem_pointwise_smul g _ _ h

end Arithmetic
open Arithmetic

theorem exists_isFrobenius (hp : p.Prime) : ∃ σ, IsFrobenius p σ :=
  let ⟨𝔭, h, m⟩ := exists_above hp
  (exists_frobenius_at hp m).imp fun _ k => ⟨𝔭, h, m, k⟩

theorem IsFrobenius.conj (h : IsFrobenius p σ) (g : GalQ) : IsFrobenius p (g * σ * g⁻¹) :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨g • 𝔭, inferInstance, natCast_mem_smul m g, conj_mem k g⟩

theorem InInertia.conj (h : InInertia p σ) (g : GalQ) : InInertia p (g * σ * g⁻¹) :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨g • 𝔭, inferInstance, natCast_mem_smul m g, by simpa only [pow_one] using conj_mem (σ := σ) (𝔭 := 𝔭) (n := 1) (by simpa) g⟩

theorem InInertia.mem (h : InInertia p σ) : σ ∈ inertia p := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

theorem isClosed_inertia (p : ℕ) : IsClosed (inertia p : Set GalQ) := Subgroup.isClosed_topologicalClosure _

theorem inertia_le {H : Subgroup GalQ} (c : IsClosed (H : Set GalQ)) : inertia p ≤ H ↔ ∀ σ, InInertia p σ → σ ∈ H :=
  ⟨fun h _ k => h k.mem, fun h => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) c⟩

instance inertia_normal (p : ℕ) : (inertia p).Normal := by
  refine ⟨fun σ h g => ?_⟩
  exact (inertia_le (H := (inertia p).comap (MulAut.conj g).toMonoidHom)
    ((isClosed_inertia p).preimage (f := fun x => g * x * g⁻¹) (by fun_prop))).2 (fun _ k => (k.conj g).mem) h

theorem map_inertia {H : Type*} [Monoid H] [TopologicalSpace H] [T1Space H] (f : GalQ →ₜ* H) (h : ∀ σ, InInertia p σ → f σ = 1)
    (m : σ ∈ inertia p) : f σ = 1 :=
  (inertia_le (H := f.toMonoidHom.ker) (isClosed_singleton.preimage f.continuous)).2 h m

theorem IsFrobenius.exists_conj (hp : p.Prime) (h : IsFrobenius p σ) (k : IsFrobenius p τ) : ∃ g, InInertia p ((g * σ * g⁻¹)⁻¹ * τ) := by
  obtain ⟨𝔭, _, m, h⟩ := h
  obtain ⟨𝔮, i, n, k⟩ := k
  obtain ⟨g, e⟩ := exists_smul_prime hp m n
  replace h := e ▸ conj_mem h g
  refine ⟨g, 𝔮, i, n, fun x => i.mem_of_pow_mem p ?_⟩
  generalize g * σ * g⁻¹ = s at h
  convert sub_mem (sub_mem (k x) (h x)) (h ((s⁻¹ * τ) • x - x)) using 1
  rw [smul_sub, ← mul_smul, mul_inv_cancel_left]; ring

def IsFrobMod (p : ℕ) (σ : GalQ) : Prop := ∃ τ, IsFrobenius p τ ∧ τ⁻¹ * σ ∈ inertia p

theorem IsFrobenius.mod (h : IsFrobenius p σ) : IsFrobMod p σ := ⟨σ, h, by simp⟩

theorem isFrobMod_iff : IsFrobMod p σ ↔ ∃ τ, IsFrobenius p τ ∧ (τ : GalQ ⧸ inertia p) = σ := by simp only [IsFrobMod, QuotientGroup.eq]

theorem IsFrobMod.conj (h : IsFrobMod p σ) (g : GalQ) : IsFrobMod p (g * σ * g⁻¹) :=
  let ⟨τ, h, e⟩ := isFrobMod_iff.1 h
  isFrobMod_iff.2 ⟨_, h.conj g, by simp [e]⟩

theorem IsFrobMod.mul (h : IsFrobMod p σ) (m : τ ∈ inertia p) : IsFrobMod p (σ * τ) :=
  h.imp fun _ k => ⟨k.1, mul_assoc _ σ τ ▸ mul_mem k.2 m⟩

theorem IsFrobMod.exists_conj (hp : p.Prime) (h : IsFrobMod p σ) (k : IsFrobMod p τ) : ∃ g, (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p := by
  obtain ⟨σ', h, e⟩ := isFrobMod_iff.1 h
  obtain ⟨τ', k, e'⟩ := isFrobMod_iff.1 k
  exact (h.exists_conj hp k).imp fun g m => QuotientGroup.eq.1 (by simpa [e, e'] using QuotientGroup.eq.2 m.mem)

theorem IsFrobMod.isConj {H : Type*} [Monoid H] (f : GalQ →* H) (u : inertia p ≤ f.ker) (hp : p.Prime) (h : IsFrobMod p σ) (k : IsFrobMod p τ) :
    IsConj (f σ) (f τ) :=
  let ⟨g, m⟩ := h.exists_conj hp k
  (f.eq_iff.2 (u m)) ▸ f.map_isConj (isConj_iff.2 ⟨g, rfl⟩)

end GaussianFoundations.Motives
