import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A

namespace SemistableCompatibility.FormallySmoothUniqueMinimalPrime
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

def HsAt (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (x : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [CommRing C] [Algebra E C], LiftingRingComputation.IsArtinLocalAlgebra E B → LiftingRingComputation.IsArtinLocalAlgebra E C →
    ∀ φ : B →ₐ[E] C, Function.Surjective φ → ∀ f : A →+* C,
    (∀ o : LocalLiftingRing.OE E, f (algebraMap _ A o) = algebraMap E C ⟨o, o.2.1⟩) →
    (∀ (π : C →ₐ[E] E) a, ((π (f a) : E) : AutomorphyLiftingStatement.Ql p) = ((x a : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql p)) →
    ∃ f' : A →+* B, (∀ o : LocalLiftingRing.OE E, f' (algebraMap _ A o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (φ : B →+* C).comp f' = f

theorem dom_at {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] [IsNoetherianRing A]
    (x : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (hs : HsAt A x) (a b : A) (hab : a * b = 0) :
    ∃ c, x c ≠ 0 ∧ (c * a = 0 ∨ c * b = 0) := by
  let := (oe E).toAlgebra
  have := frac E
  have := RingHom.ker_isPrime x
  let S := Localization.AtPrime (RingHom.ker x)
  have hu : ∀ o : nonZeroDivisors (OE E), IsUnit (algebraMap (OE E) S o) := fun o => by
    rw [IsScalarTower.algebraMap_apply (OE E) A S]
    refine IsLocalization.map_units S (⟨_, fun h => nonZeroDivisors.coe_ne_zero o ?_⟩ :
      (RingHom.ker x).primeCompl)
    have h1 := x.commutes (o : OE E)
    rw [RingHom.mem_ker.1 h] at h1
    exact h1.symm
  let : Algebra E S := (IsLocalization.lift hu).toAlgebra
  have hE : ∀ o : OE E, algebraMap E S (oe E o) = algebraMap A S (algebraMap _ _ o) := fun o =>
    IsLocalization.lift_eq hu o
  have ext : ∀ (B : Type) [CommRing B] [Algebra E B] (f : A →+* B),
      (∀ o : OE E, f (algebraMap _ A o) = algebraMap E B (oe E o)) →
      (∀ y : (RingHom.ker x).primeCompl, IsUnit (f y)) →
      ∃ F : S →ₐ[E] B, ∀ a, F (algebraMap A S a) = f a := fun B _ _ f h1 h2 =>
    ⟨⟨IsLocalization.lift h2, fun z => RingHom.congr_fun (IsLocalization.ringHom_ext
      (nonZeroDivisors (OE E)) (j := (IsLocalization.lift h2).comp (algebraMap E S))
      (k := algebraMap E B) (RingHom.ext fun o => (congrArg (IsLocalization.lift h2) (hE o)).trans
        ((IsLocalization.lift_eq h2 _).trans (h1 o)))) z⟩, IsLocalization.lift_eq h2⟩
  obtain ⟨X, -⟩ := ext E ((oe E).comp (x : A →+* OE E)) (fun o => congrArg (oe E) (x.commutes o))
    fun y => IsUnit.mk0 _ fun h => y.2 (RingHom.mem_ker.2 (Subtype.ext (congrArg
      (fun e : E => (e : Ql p)) h)))
  have hD : IsDomain S := dom_of_lifts X fun B C _ _ _ _ hB hC φ hφ f => by
    obtain ⟨f', h1, h2⟩ := hs B C hB hC φ hφ ((f : S →+* C).comp (algebraMap A S)) (fun o =>
      (congrArg f (hE o).symm).trans (f.commutes _)) fun π a => by
        let g := π.comp f
        have hg : Function.Surjective g := fun e => ⟨algebraMap E S e, g.commutes e⟩
        have hk : RingHom.ker g = maximalIdeal S :=
          IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hg)
        have hm : algebraMap A S (a - algebraMap _ A (x a)) ∈ maximalIdeal S :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker x) _).2
            (by rw [RingHom.mem_ker, map_sub, x.commutes]; exact sub_self _)
        rw [← hk, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero, ← hE, g.commutes] at hm
        change (((g (algebraMap A S a)) : E) : Ql p) = _
        rw [hm]
        rfl
    have := hB.2.1
    have := hC.2.1
    have := IsLocalHom.of_surjective (φ : B →+* C) hφ
    obtain ⟨F, hF⟩ := ext B f' h1 fun y => (isUnit_map_iff (φ : B →+* C) _).1 (by
      rw [← RingHom.comp_apply, h2]
      exact (IsLocalization.map_units S y).map f)
    refine ⟨F, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (RingHom.ker x).primeCompl
      (RingHom.ext fun a => ?_))⟩
    exact (congrArg φ (hF a)).trans (RingHom.congr_fun h2 a)
  have h0 : algebraMap A S a * algebraMap A S b = 0 := by rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.1 h0 with h | h <;>
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker x).primeCompl S _).1 h
  exacts [⟨c, c.2, .inl hc⟩, ⟨c, c.2, .inr hc⟩]

theorem dom_quot (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (x : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)
    (hI : I ≤ RingHom.ker x) (hs : FormallySmoothAtQuotient A.R I x) (a b : A.R) (hab : a * b ∈ I) :
    ∃ c, x c ≠ 0 ∧ (c * a ∈ I ∨ c * b ∈ I) := by
  have hx : ∀ a ∈ I, x a = 0 := fun a ha => hI ha
  let x0 := Ideal.Quotient.liftₐ I x hx
  have h0 : HsAt (A.R ⧸ I) x0 := fun B C _ _ _ _ hB hC φ hφ f h1 h2 => by
    obtain ⟨f', k1, k2, k3⟩ := hs B C hB hC φ hφ (f.comp (Ideal.Quotient.mk I))
      (fun r hr => by
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero])
      (fun o => h1 o) fun π a => h2 π (Ideal.Quotient.mk I a)
    exact ⟨Ideal.Quotient.lift I f' (fun a ha => k1 ha), fun o => k2 o,
      Ideal.Quotient.ringHom_ext (RingHom.ext fun a => RingHom.congr_fun k3 a)⟩
  obtain ⟨c, hc, h⟩ := dom_at x0 h0 (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)
    (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hab)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨c, hc, h.imp (fun h => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact h))
    fun h => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact h)⟩

end SemistableCompatibility.FormallySmoothUniqueMinimalPrime
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
namespace T
variable (p : ℕ) [Fact p.Prime]
def GenSurj : Prop := ∀ (E K : PadicCoeffField p) (n c : ℕ) (ρ : Γ p → GL (Fin n) (OE E))
  (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))) (a : GL (Fin n) (BmaxPlusWithCoefficients p (OE E)))
  (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))), FiniteDimensional ℚ_[p] E → FiniteDimensional ℚ_[p] K →
  IsRepL K.fixingSubgroup (toL ρ) → HasInvariantPeriodColumns K.fixingSubgroup ρ P →
  P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _) → P.map (fSp p _) = P * a.val.map C →
  (P.map fun f => derivative f) = -(P * N.map C) → N * a.val = (p : BmaxPlusWithCoefficients p (OE E)) • (a.val * N.map (fB _)) →
  (∀ i j, a.val i j ∈ K0 (OE E) K ∧ a⁻¹.val i j ∈ K0 (OE E) K ∧ N i j ∈ K0 (OE E) K) →
  IsWeilDeligneGeneric K.fixingSubgroup (toL ρ) → ∀ Z : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)), (∀ i j, Z i j ∈ K0 (OE E) K) →
  ∃ Z₁ Z₂ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)), (∀ i j, Z₁ i j ∈ K0 (OE E) K ∧ Z₂ i j ∈ K0 (OE E) K) ∧
    Z = (Z₁ * N - N * Z₁) - ((p : BmaxPlusWithCoefficients p (OE E)) • (a.val * Z₂.map (fB _) * a⁻¹.val) - Z₂)
end T
end
end SemistableCompatibility
end
