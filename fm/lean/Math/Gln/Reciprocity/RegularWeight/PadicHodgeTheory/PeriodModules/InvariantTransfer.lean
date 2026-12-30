import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.DualNumberPeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open PadicHodge PadicHodge.W PadicHodge.Z BreuilKisin.LimitsOfData
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodTransferToIntegers
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem period_integers_of_restrictScalars (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (n f : ℕ) (ρ : Γ p → GL (Fin n) (OE E))
    {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (N : ℕ) (x : Fin (n * d) → B0 p) (hx : x ≠ 0)
    (hi : ∀ g ∈ H, (rM e (ρ g).val).map (BreuilKisin.aB ℤ_[p]) *ᵥ (fun c => BreuilKisin.gB ℤ_[p] g (x c)) = W.zB p ℤ_[p] (chi g) ^ N • x)
    (hf : ∀ c, (BreuilKisin.fB (p := p) ℤ_[p])^[f] (x c) = (p : B0 p) ^ (f * N) * x c) :
    ∃ y : Fin n → BmaxPlusWithCoefficients p (OE E), y ≠ 0 ∧ IsTwistedInvariant H (fun h => (ρ h).val) N y ∧
      ∀ l, (BreuilKisin.fB (p := p) (OE E))^[f] (y l) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * N) * y l := by
  obtain ⟨r, r₀, c, c1, c2, c3, c4, -, c6⟩ := (BreuilKisin.ops p).res (OE E) n d e
  have hA : Coef p (OE E) := integers_isCoefficientRing E
  have c0 : ∀ y : Fin (n * d) → ℤ_[p], c (BreuilKisin.aB ℤ_[p] ∘ y) = BreuilKisin.aB (OE E) ∘ (bb n e).equivFun.symm y := fun y => by
    ext i
    simp only [c1, Function.comp_apply, x_aB, bb_equivFun_symm_eq_sum, map_sum, Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hr : ∀ a, r₀ a = rM e a := fun a => Matrix.toLin'.injective (LinearMap.ext fun y => by
    have := c2 (a.map (BreuilKisin.aB (OE E))) (BreuilKisin.aB ℤ_[p] ∘ y)
    rw [c3, c0, show (r₀ a).map (BreuilKisin.aB (p := p) ℤ_[p]) *ᵥ (BreuilKisin.aB ℤ_[p] ∘ y) = BreuilKisin.aB ℤ_[p] ∘ (r₀ a *ᵥ y) from
      funext fun i => (RingHom.map_mulVec _ _ _ _).symm, c0] at this
    have h2 : (bb n e).equivFun.symm (r₀ a *ᵥ y) = a *ᵥ (bb n e).equivFun.symm y := funext fun i =>
      aB_inj hA ((congrFun this i).trans (RingHom.map_mulVec _ _ _ _).symm)
    obtain ⟨x, rfl⟩ := (bb n e).equivFun.surjective y
    simp only [Matrix.toLin'_apply, rM]
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply] at h2
    rw [h2]
    exact (LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p]) x).symm)
  have cg : ∀ g y, c (BreuilKisin.gB ℤ_[p] g ∘ y) = BreuilKisin.gB (OE E) g ∘ c y := fun g y => by
    ext i
    simp only [c1, Function.comp_apply, map_sum, map_mul, coeffMap_galois_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show BreuilKisin.gB (OE E) g (BreuilKisin.aB (OE E) (e k)) = BreuilKisin.aB (OE E) (e k) from
      (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_coeff _ _))]
  have cf : ∀ y, c (BreuilKisin.fB ℤ_[p] ∘ y) = BreuilKisin.fB (OE E) ∘ c y := fun y => by
    ext i
    simp only [c1, Function.comp_apply, map_sum, map_mul, coeffMap_frobenius_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show BreuilKisin.fB (OE E) (BreuilKisin.aB (OE E) (e k)) = BreuilKisin.aB (OE E) (e k) from
      (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_coeff _ _))]
  have cs : ∀ b y, c (b • y) = (mx (Algebra.ofId ℤ_[p] (OE E))).B b • c y := fun b y => by
    ext i
    rw [Pi.smul_apply, c1, c1, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  have xz : ∀ s, (mx (Algebra.ofId ℤ_[p] (OE E))).B (W.zB p ℤ_[p] s) = W.zB p (OE E) s := fun s => by
    simp [W.zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mx]
  refine ⟨c x, fun h0 => hx (c.injective (by rw [h0, map_zero])), fun g hg => ?_, fun l => ?_⟩
  · have e1 : (fun i => BreuilKisin.gB (OE E) g (c x i)) = c (BreuilKisin.gB ℤ_[p] g ∘ x) := (cg g x).symm
    rw [e1, ← c2, c3, hr]
    exact (congrArg c (hi g hg)).trans (by rw [cs, map_pow, xz])
  · have e2 : ∀ k, c ((BreuilKisin.fB ℤ_[p])^[k] ∘ x) = (BreuilKisin.fB (OE E))^[k] ∘ c x := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_assoc, cf, ih, Function.iterate_succ', Function.comp_assoc]
    have e3 : (BreuilKisin.fB ℤ_[p])^[f] ∘ x = ((p : B0 p) ^ (f * N)) • x := funext fun c => hf c
    have := congrFun (e2 f) l
    rw [e3, cs, map_pow, map_natCast] at this
    exact this.symm
end
end PeriodTransferToIntegers

theorem perTr (p : ℕ) [Fact p.Prime] : PerTr p := by
  intro E _ H n f ρ _ _ _ _ ⟨v, hv, hi, hf⟩
  obtain ⟨d, e⟩ : ∃ d, Nonempty (Module.Basis (Fin d) ℤ_[p] (OE E)) :=
    ⟨_, ⟨Module.finBasis ℤ_[p] (OE E)⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨u, hu, hui, huf⟩ := PeriodBasisRepresentation.exists_padicInt_period_transfer E H n f ρ e v hv hi hf
  obtain ⟨N, x, hx, hxi, hxf⟩ := PeriodCoefficientTransfer₂.toB0 H (fun g => rM e (ρ g).val) f u hu hui huf
  obtain ⟨y, hy, hyi, hyf⟩ := PeriodTransferToIntegers.period_integers_of_restrictScalars E H n f ρ e N x hx hxi hxf
  exact ⟨N, y, hy, hyi, hyf⟩

end PeriodModule
end
section

open PadicHodge PadicHodge.G

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodRingGaloisLift
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev σR (g : Γ p) : BdR p →+* BdR p := (σD g).toRingHom

theorem σR_mul (g h : Γ p) (y : BdR p) : σR (g * h) y = σR g (σR h y) := W.sD_mul g h y

theorem σR_d (g : Γ p) (x : BdRPlus p) : σR g (W.dD p x) = W.dD p (σDp g x) := W.sD_d g x

theorem t_dvd {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (k : ℕ) (hk : 1 ≤ k) (z : BdRPlus p)
    (h : ∀ g ∈ U, ∃ w, σDp g z - fD p (epsL g) ^ k * z = W.tD p * w) : ∃ w, z = W.tD p * w := by
  have h0 : thD p z = 0 := by
    refine (tate U hU (thD p z)).2 k (by omega) fun g hg => ?_
    obtain ⟨w, hw⟩ := h g hg
    have := congrArg (thD p) hw
    obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
    have ht : thD p (W.tD p) = 0 := by
      have e := congrArg (thD p) hu
      rw [map_mul, thetaBdR_xi] at e
      exact (mul_eq_zero.1 e).resolve_right ((G.D_unit _).1 u.isUnit)
    rw [map_sub, map_mul, map_mul, map_pow, ht, zero_mul, sub_eq_zero, thetaBdR_galois, thetaBdR_algClosureToBdRPlus] at this
    rw [this]
    simp only [Units.val_pow_eq_pow_val, zpow_natCast, PadicComplex.coe_eq, map_pow]
  obtain ⟨c, hc⟩ := (thetaBdR_eq_zero_iff_xi_dvd z).1 h0
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  exact ⟨u * c, by rw [hc, ← hu, mul_assoc]⟩

theorem σR_t (g : Γ p) : σR g (W.dD p (W.tD p)) = W.dD p (fD p (epsL g)) * W.dD p (W.tD p) := by
  rw [σR_d, W.galois_tBdRPlus, map_mul]

theorem lift {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (n : ℕ) (y : BdR p)
    (hy : ∀ g ∈ U, ∃ z, W.dD p (W.tD p) ^ n * (σR g y - y) = W.dD p z) :
    ∃ z, W.dD p (W.tD p) ^ n * y = W.dD p z := by
  obtain ⟨k, z₀, hz⟩ := W.D_rep y
  rw [W.tUnit_bdR_val] at hz
  induction k generalizing z₀ with
  | zero => exact ⟨W.tD p ^ n * z₀, by rw [map_mul, map_pow, hz, pow_zero, one_mul]⟩
  | succ k ih =>
    by_cases hkn : k + 1 ≤ n
    · refine ⟨W.tD p ^ (n - (k + 1)) * z₀, ?_⟩
      rw [map_mul, map_pow, hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    · have e : W.dD p (W.tD p) ^ (k + 1) =
          W.dD p (W.tD p) * W.dD p (W.tD p) ^ (k - n) * W.dD p (W.tD p) ^ n := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        congr 1
        omega
      obtain ⟨w, hw⟩ := t_dvd hU (k + 1) (by omega) z₀ fun g hg => by
        obtain ⟨zg, hzg⟩ := hy g hg
        refine ⟨fD p (epsL g) ^ (k + 1) * W.tD p ^ (k - n) * zg, PadicHodge.W.dD_injective ?_⟩
        have h1 := congrArg (σR g) hz
        rw [σR_d, map_mul, map_pow, σR_t] at h1
        simp only [map_sub, map_mul, map_pow]
        rw [h1, hz, ← hzg, mul_pow, e]
        ring
      refine ih w ?_
      have hT : IsUnit (W.dD p (W.tD p)) := by rw [← W.tUnit_bdR_val]; exact (W.tU p).isUnit
      refine hT.mul_left_cancel ?_
      rw [← map_mul, ← hw, hz, pow_succ']
      ring

end
end PeriodRingGaloisLift
end PeriodModule
end
section

open PadicHodge PadicHodge.G
open scoped Classical

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodCoefficientDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem isCoefficientRing_integers (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Coef p (OE E) := ((PadicHodge.nat (p := p)).fin E inferInstance).1

variable (E) in
def ConjugatesFixingSubgroup : Subgroup (Γ p) := ⨅ σ : Sg E, (σ.fieldRange).fixingSubgroup

theorem isOpen_coefficientFixingSubgroup : IsOpen (ConjugatesFixingSubgroup E : Set (Γ p)) := by
  have : ∀ σ : Sg E, IsOpen ((σ.fieldRange).fixingSubgroup : Set (Γ p)) := fun σ => by
    have : FiniteDimensional ℚ_[p] σ.fieldRange :=
      LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ).toLinearEquiv
    exact BreuilKisin.GaloisInvariantsOfPeriods.K_open _
  rw [ConjugatesFixingSubgroup, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite this

omit [FiniteDimensional ℚ_[p] E] in
theorem apply_embedding_eq_of_mem_UE {g : Γ p} (hg : g ∈ ConjugatesFixingSubgroup E) (σ : Sg E) (a : E) : g (σ a) = σ a := by
  have := (Subgroup.mem_iInf.1 hg) σ
  exact this ⟨σ a, a, rfl⟩

def pr (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p :=
  (Pi.evalRingHom (fun _ : Sg E => BdRPlus p) σ).comp (PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p))).symm.toRingHom

theorem pr_apply_cmp_cmpT (σ : Sg E) (b : Sg E → BdRPlus p) : pr σ (PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p)) b) = b σ := by
  simp [pr]

theorem pr_rD_aR_eq_fD (σ : Sg E) (a : OE E) : pr σ (coeffAinfToBdRPlus p _ (aR p _ a)) = fD p (σ ⟨a, a.2.1⟩) := by
  rw [← cmp_coef (hC := PadicHodge.deRham_component_decomposition (p := p)), pr_apply_cmp_cmpT, coe_algClosureToBdRPlus]

theorem pr_jD_eq_self (σ : Sg E) (b : BdRPlus p) : pr σ (jD p _ b) = b := by
  rw [← cmp_const (hC := PadicHodge.deRham_component_decomposition (p := p)), pr_apply_cmp_cmpT]

theorem pr_gD_of_mem_UE (σ : Sg E) {g : Γ p} (hg : g ∈ ConjugatesFixingSubgroup E) (y : BdRPlusWithCoefficients p (OE E)) :
    pr σ (gD _ g y) = σDp g (pr σ y) := by
  obtain ⟨b, rfl⟩ := (PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p))).surjective y
  rw [gD_cmp_eq_cmp_galois _ g (fun σ a => apply_embedding_eq_of_mem_UE hg σ a), pr_apply_cmp_cmpT, pr_apply_cmp_cmpT]

theorem proj_embeddingIdempotent (σ : Sg E) : pr σ (eS E σ) = 1 := by
  rw [← cmp_single (hC := PadicHodge.deRham_component_decomposition (p := p)), pr_apply_cmp_cmpT]; simp

theorem embeddingIdempotent_mul_eq (σ : Sg E) (y : BdRPlusWithCoefficients p (OE E)) :
    eS E σ * y = PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p)) (Pi.single σ (pr σ y)) := by
  obtain ⟨b, rfl⟩ := (PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p))).surjective y
  rw [← cmp_single (hC := PadicHodge.deRham_component_decomposition (p := p)), ← map_mul, pr_apply_cmp_cmpT]
  congr 1
  funext τ
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

theorem xiD_eq : xiD p (OE E) = PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p)) (fun _ => aD p (xi p)) := by
  rw [cmp_const, jD_aD_eq_rD_iR]; rfl

theorem xi_pow_dvd_embeddingIdempotent_mul_iff (σ : Sg E) (k : ℕ) (y : BdRPlusWithCoefficients p (OE E)) :
    xiD p (OE E) ^ k ∣ eS E σ * y ↔ aD p (xi p) ^ k ∣ pr σ y := by
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg (pr σ) hc
    rw [map_mul, map_mul, proj_embeddingIdempotent, one_mul, map_pow, xiD_eq, pr_apply_cmp_cmpT] at this
    exact ⟨pr σ c, this⟩
  · rintro ⟨w, hw⟩
    refine ⟨PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p)) (Pi.single σ w), ?_⟩
    rw [embeddingIdempotent_mul_eq, hw, xiD_eq, ← map_pow (PadicHodge.cmp E (PadicHodge.deRham_component_decomposition (p := p))), ← map_mul]
    congr 1
    funext τ
    by_cases h : τ = σ
    · subst h; simp
    · simp [h]

end
end PeriodCoefficientDivisibility
end PeriodModule
end
section

open PadicHodge PadicHodge.G

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodEmbeddingComponent
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def Φ (σ : Sg E) : BmaxPlusWithCoefficients p (OE E) →+* BdRPlus p := (PeriodCoefficientDivisibility.pr σ).comp (io (PeriodCoefficientDivisibility.isCoefficientRing_integers E))

theorem Φ_eq (σ : Sg E) (y : BmaxPlusWithCoefficients p (OE E)) : Φ σ y = PeriodCoefficientDivisibility.pr σ (iota p _ y) := by
  rw [Φ, RingHom.comp_apply, ← coe_bmaxToDeRham_eq_iota (PeriodCoefficientDivisibility.isCoefficientRing_integers E)]

theorem Φ_aB (σ : Sg E) (a : OE E) : Φ σ (BreuilKisin.aB _ a) = fD p (σ ⟨a, a.2.1⟩) := by
  rw [Φ, RingHom.comp_apply, BreuilKisin.aB, RingHom.comp_apply, (isIota_bmaxToDeRham (PeriodCoefficientDivisibility.isCoefficientRing_integers E)).1, PeriodCoefficientDivisibility.pr_rD_aR_eq_fD]

theorem embeddingComponent_galois (σ : Sg E) {g : Γ p} (hg : g ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E) (y : BmaxPlusWithCoefficients p (OE E)) :
    Φ σ (BreuilKisin.gB _ g y) = σDp g (Φ σ y) := by
  rw [Φ_eq, Φ_eq, ((PadicHodge.drs (p := p)) (OE E) (PeriodCoefficientDivisibility.isCoefficientRing_integers E)).iota_σ, PeriodCoefficientDivisibility.pr_gD_of_mem_UE σ hg]

theorem embeddingComponent_padicInt (σ : Sg E) (c : ℤ_[p]) : Φ σ (PadicHodge.W.zB p _ c) = fD p (algebraMap ℤ_[p] _ c) := by
  rw [Φ, RingHom.comp_apply, PadicHodge.W.zB, RingHom.comp_apply, (isIota_bmaxToDeRham (PeriodCoefficientDivisibility.isCoefficientRing_integers E)).1, RingHom.comp_apply,
    ← jD_aD_eq_rD_iR, PeriodCoefficientDivisibility.pr_jD_eq_self, algClosureToBdRPlus_padicInt]

theorem Φ_chi (σ : Sg E) (g : Γ p) : Φ σ (PadicHodge.W.zB p _ (chi g)) = fD p (epsL g) := by
  rw [embeddingComponent_padicInt, cyclotomicCharacter_val_eq_algebraMap]

end
end PeriodEmbeddingComponent
end PeriodModule
end
section

open PadicHodge PadicHodge.G PeriodModule.DualNumberPeriodSplitting
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodRingSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem aB_split (w : IntegralDualNumber E) : BreuilKisin.aB (IntegralDualNumber E) w = iE E (BreuilKisin.aB _ w.fst) + eB E * iE E (BreuilKisin.aB _ w.snd) := by
  have hw : w = inE E w.fst + DualNumber.eps * inE E w.snd := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [RingHom.map_add, RingHom.map_mul, iE_aB_eq_aB_inE, iE_aB_eq_aB_inE]

theorem gal_split {ι : Type} [Fintype ι] (W : Matrix ι ι (IntegralDualNumber E)) (g : Γ p) (u v : ι → BmaxPlusWithCoefficients p (OE E)) (J : ι) :
    ((W.map (BreuilKisin.aB _)) *ᵥ fun I => BreuilKisin.gB _ g (iE E (u I) + eB E * iE E (v I))) J =
      iE E (((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) J) +
      eB E * iE E ((((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (v I)) J) +
        (((W.map TrivSqZeroExt.snd).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) J)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_add, map_mul, gB_iE_comm, gB_eB_eq_self, map_sum]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aB_split]
  linear_combination (iE E (BreuilKisin.aB (OE E) (W J I).snd) * iE E (BreuilKisin.gB (OE E) g (v I))) * eB_mul_self_eq_zero (E := E)

theorem per_split {ι : Type} [Fintype ι] (W : Matrix ι ι (IntegralDualNumber E)) (g : Γ p) (c : ℤ_[p]) (n : ℕ)
    (u v : ι → BmaxPlusWithCoefficients p (OE E))
    (h : (W.map (BreuilKisin.aB _)) *ᵥ (fun I => BreuilKisin.gB _ g (iE E (u I) + eB E * iE E (v I))) =
      (PadicHodge.W.zB p (IntegralDualNumber E) c ^ n) • fun I => iE E (u I) + eB E * iE E (v I)) :
    ((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) = (PadicHodge.W.zB p (OE E) c ^ n) • u ∧
    ((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (v I)) +
      ((W.map TrivSqZeroExt.snd).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) = (PadicHodge.W.zB p (OE E) c ^ n) • v := by
  have hz : PadicHodge.W.zB p (IntegralDualNumber E) c = iE E (PadicHodge.W.zB p (OE E) c) := (mx_zB_eq_zB (inE E) c).symm
  have key : ∀ J, ((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) J =
      PadicHodge.W.zB p (OE E) c ^ n * u J ∧
      (((W.map TrivSqZeroExt.fst).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (v I)) J +
        ((W.map TrivSqZeroExt.snd).map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (u I)) J) =
      PadicHodge.W.zB p (OE E) c ^ n * v J := fun J => split_eq (E := E) (by
    have := congrFun h J
    rw [gal_split] at this
    rw [this, Pi.smul_apply, smul_eq_mul, hz, ← RingHom.map_pow, RingHom.map_mul, RingHom.map_mul]
    try ring)
  refine ⟨funext fun J => ?_, funext fun J => ?_⟩
  · rw [(key J).1, Pi.smul_apply, smul_eq_mul]
  · rw [Pi.add_apply, (key J).2, Pi.smul_apply, smul_eq_mul]

end
end PeriodRingSplitting
end PeriodModule
end
section

open PadicHodge PadicHodge.G PeriodModule.DualNumberPeriodSplitting TrivSqZeroExt
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberInvariantKernel
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

abbrev dualNumberInl (S : Type) [CommRing S] : S →+* DualNumber S := inlHom S S

def dmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun z := inl (f z.fst) + inr (f z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [snd_mul, fst_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem dualNumberMap_fst₃ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : DualNumber R) :
    (dmap f z).fst = f z.fst := by simp [dmap]
theorem dualNumberMap_snd₃ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : DualNumber R) :
    (dmap f z).snd = f z.snd := by simp [dmap]

theorem map_dmap_eq_fst_add_eps_smul_snd {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} (M : Matrix ι ι (DualNumber R)) :
    M.map (dmap f) = ((M.map fst).map f).map (dualNumberInl S) + (DualNumber.eps : DualNumber S) • ((M.map snd).map f).map (dualNumberInl S) := by
  ext a b <;> simp [dualNumberMap_fst₃, dualNumberMap_snd₃]

abbrev φσ (σ : Sg E) : OE E →+* BdRPlus p := (PeriodEmbeddingComponent.Φ σ).comp (BreuilKisin.aB (OE E))

theorem Φ_mulVec (σ : Sg E) {ι : Type} [Fintype ι] (A : Matrix ι ι (OE E)) {g : Γ p} (hg : g ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E)
    (y : ι → BmaxPlusWithCoefficients p (OE E)) (J : ι) :
    PeriodEmbeddingComponent.Φ σ ((A.map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (y I)) J) =
      ((A.map (φσ σ)) *ᵥ fun I => σDp g (PeriodEmbeddingComponent.Φ σ (y I))) J := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, PeriodEmbeddingComponent.embeddingComponent_galois σ hg, RingHom.comp_apply]

section gen
variable {R S : Type} [CommRing R] [CommRing S] {m i : ℕ}

theorem fst_snd_map_twisted_compound (ψ : R →+* S) (ρ : Matrix (Fin m) (Fin m) (DualNumber R)) (η : (DualNumber R)ˣ) :
    ((((η⁻¹ : (DualNumber R)ˣ) : DualNumber R) • cmp i ρ).map fst).map ψ =
      ψ ((η⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst • cmp i ((ρ.map fst).map ψ) ∧
    ((((η⁻¹ : (DualNumber R)ˣ) : DualNumber R) • cmp i ρ).map snd).map ψ =
      ψ ((η⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst •
        (cmp i (((ρ.map fst).map ψ).map (dualNumberInl S) + (DualNumber.eps : DualNumber S) • ((ρ.map snd).map ψ).map (dualNumberInl S))).map snd +
      ψ ((η⁻¹ : (DualNumber R)ˣ) : DualNumber R).snd • cmp i ((ρ.map fst).map ψ) := by
  have h1 : cmp i (((ρ.map fst).map ψ).map (dualNumberInl S) + (DualNumber.eps : DualNumber S) • ((ρ.map snd).map ψ).map (dualNumberInl S)) =
      (cmp i ρ).map (dmap ψ) := by
    rw [← CompoundMinorVanishing.cmp_map, map_dmap_eq_fst_add_eps_smul_snd]
  have h2 : (cmp i ρ).map (fun z => ψ z.fst) = cmp i ((ρ.map fst).map ψ) := by
    have := CompoundMinorVanishing.cmp_map (i := i) ((ψ.comp (fstHom R R R).toRingHom)) ρ
    rw [Matrix.map_map]
    exact this.symm
  constructor
  · ext a b
    have := congrFun (congrFun h2 a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, fst_mul, map_mul] at this ⊢
    rw [this]
  · ext a b
    have e1 := congrFun (congrFun h1 a) b
    have e2 := congrFun (congrFun h2 a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, snd_mul, map_add, map_mul, Matrix.add_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at e2 ⊢
    rw [Matrix.map_apply] at e1
    rw [e1, dualNumberMap_snd₃, ← e2]
end gen

def vP (y : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : BmaxPlusWithCoefficients p (OE E) := (split y).choose_spec.choose

theorem split' (y : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : y = iE E (pE E y) + eB E * iE E (vP y) := by
  obtain ⟨u, v, h⟩ := split y
  have hv := (split y).choose_spec.choose_spec
  have hu : pE E y = (split y).choose := by
    conv_lhs => rw [hv]
    rw [map_add, map_mul, pE_iE_eq_self, pE_eB_eq_zero, zero_mul, add_zero]
  rw [hu]
  exact hv

abbrev ψ (σ : Sg E) : OE E →+* BdR p := (PadicHodge.W.dD p).comp (φσ σ)

def DeRhamImage (σ : Sg E) {ι : Type} (y : ι → BmaxPlusWithCoefficients p (OE E)) : ι → BdR p := fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ (y J))

theorem map_eq (σ : Sg E) {ι : Type} [Fintype ι] (A : Matrix ι ι (OE E)) {g : Γ p} (hg : g ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E)
    (y : ι → BmaxPlusWithCoefficients p (OE E)) :
    (fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ ((A.map (BreuilKisin.aB _) *ᵥ fun I => BreuilKisin.gB _ g (y I)) J))) =
      (A.map (ψ σ)) *ᵥ fun I => PeriodRingGaloisLift.σR g (DeRhamImage σ y I) := by
  funext J
  rw [Φ_mulVec σ A hg]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, DeRhamImage, PeriodRingGaloisLift.σR_d, RingHom.comp_apply]

theorem map_smul (σ : Sg E) {ι : Type} (c : ℤ_[p]) (n : ℕ) (y : ι → BmaxPlusWithCoefficients p (OE E)) :
    (fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ (((PadicHodge.W.zB p (OE E) c ^ n) • y) J))) =
      (PadicHodge.W.dD p (fD p (algebraMap ℤ_[p] _ c)) ^ n) • DeRhamImage σ y := by
  funext J
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, PeriodEmbeddingComponent.embeddingComponent_padicInt, DeRhamImage]

theorem inv_fst (η₀ : (OE E)ˣ) (η : (IntegralDualNumber E)ˣ) (hη : prE E (η : IntegralDualNumber E) = η₀) :
    (((η⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E)).fst * η₀ = 1 := by
  have := congrArg (prE E) (η.inv_mul)
  rw [map_mul, hη, map_one] at this
  exact this

theorem inv_snd (η₀ : (OE E)ˣ) (η : (IntegralDualNumber E)ˣ) (hη : prE E (η : IntegralDualNumber E) = η₀) :
    (η₀ : OE E) ^ 2 * (((η⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E)).snd = -(η : IntegralDualNumber E).snd := by
  have h1 := inv_fst η₀ η hη
  have h2 := congrArg TrivSqZeroExt.snd (η.mul_inv)
  have hf : (η : IntegralDualNumber E).fst = η₀ := hη
  simp only [snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, snd_one, hf] at h2
  linear_combination (η₀ : OE E) * h2 - (η : IntegralDualNumber E).snd * h1

theorem K_eq (σ : Sg E) {H : Subgroup (Γ p)} {m i g : ℕ} {k : Sg E → ℕ}
    (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (ρ₀ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (IntegralDualNumber E)ˣ)
    (η₀ : Γ p → (OE E)ˣ) (x : Sub m i → BmaxPlusWithCoefficients p (IntegralDualNumber E)) (hx : Per H (twistedExteriorPower₂ i ρ η) (inE E) g k x) (h : Γ p)
    (hH : h ∈ H) (hU : h ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E) (hρ : (ρ h).map (prE E) = (ρ₀ h).val) (hη : prE E (η h : IntegralDualNumber E) = η₀ h) :
    (cmp i ((ρ₀ h).val.map (ψ σ)) *ᵥ fun J => PeriodRingGaloisLift.σR h (DeRhamImage σ (fun J => pE E (x J)) J)) =
        (PadicHodge.W.dD p (fD p (epsL h)) ^ g * ψ σ (η₀ h)) • DeRhamImage σ (fun J => pE E (x J)) ∧
      (cmp i ((ρ₀ h).val.map (ψ σ)) *ᵥ fun J => PeriodRingGaloisLift.σR h (DeRhamImage σ (fun J => vP (x J)) J)) +
        (cmp i (((ρ₀ h).val.map (ψ σ)).map (dualNumberInl _) +
          (DualNumber.eps : DualNumber (BdR p)) • (((ρ h).map epsP).map (ψ σ)).map (dualNumberInl _))).map snd *ᵥ
            (fun J => PeriodRingGaloisLift.σR h (DeRhamImage σ (fun J => pE E (x J)) J)) =
        (PadicHodge.W.dD p (fD p (epsL h)) ^ g * ψ σ (η₀ h)) • DeRhamImage σ (fun J => vP (x J)) +
          (PadicHodge.W.dD p (fD p (epsL h)) ^ g * ψ σ (η h : IntegralDualNumber E).snd) • DeRhamImage σ (fun J => pE E (x J)) := by
  set u : Sub m i → BmaxPlusWithCoefficients p (OE E) := fun J => pE E (x J)
  set v : Sub m i → BmaxPlusWithCoefficients p (OE E) := fun J => vP (x J)
  have hx' : x = fun J => iE E (u J) + eB E * iE E (v J) := funext fun J => split' (x J)
  have hg := hx.2.1 h hH
  rw [hx'] at hg
  obtain ⟨O0, O1⟩ := PeriodRingSplitting.per_split _ h (chi h) g u v hg
  obtain ⟨P0, P1⟩ := fst_snd_map_twisted_compound (i := i) (ψ σ) (ρ h) (η h)
  have hf : (ρ h).map fst = (ρ₀ h).val := hρ
  have hs : (ρ h).map snd = (ρ h).map epsP := rfl
  rw [hf] at P0 P1
  rw [hs] at P1
  set c₀ := ψ σ (((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst
  set c₁ := ψ σ (((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd
  set e := ψ σ (η₀ h)
  set χ := PadicHodge.W.dD p (fD p (epsL h))
  have hce : c₀ * e = 1 := by rw [← map_mul, inv_fst _ _ hη, map_one]
  have hcs : e ^ 2 * c₁ = -ψ σ (η h : IntegralDualNumber E).snd := by rw [← map_pow, ← map_mul, inv_snd _ _ hη, map_neg]
  have Q0 := congrArg (fun y => fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ (y J))) O0
  rw [map_eq σ _ hU, map_smul, twistedExteriorPower₂, P0] at Q0
  have Q1 := congrArg (fun y => fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ (y J))) O1
  simp only [Pi.add_apply, map_add] at Q1
  have Q1' : (fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ ((((twistedExteriorPower₂ i ρ η h).map fst).map (BreuilKisin.aB _) *ᵥ
      fun I => BreuilKisin.gB _ h (v I)) J))) + (fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ ((((twistedExteriorPower₂ i ρ η h).map snd).map (BreuilKisin.aB _) *ᵥ
      fun I => BreuilKisin.gB _ h (u I)) J))) = fun J => PadicHodge.W.dD p (PeriodEmbeddingComponent.Φ σ (((PadicHodge.W.zB p (OE E) (chi h) ^ g) • v) J)) :=
    funext fun J => congrFun Q1 J
  rw [map_eq σ _ hU, map_eq σ _ hU, map_smul, twistedExteriorPower₂, P0, P1] at Q1'
  rw [← cyclotomicCharacter_val_eq_algebraMap] at Q0 Q1'
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec] at Q0 Q1'
  have hec : e * c₀ = 1 := by rw [mul_comm]; exact hce
  have H0 : (cmp i ((ρ₀ h).val.map (ψ σ)) *ᵥ fun J => PeriodRingGaloisLift.σR h (DeRhamImage σ u J)) = (χ ^ g * e) • DeRhamImage σ u := by
    have := congrArg (fun w => e • w) Q0
    simp only [smul_smul, hec, one_smul] at this
    rw [this, mul_comm]
  refine ⟨H0, ?_⟩
  have := congrArg (fun w => e • w) Q1'
  simp only [smul_add, smul_smul, hec, one_smul] at this
  rw [H0, smul_smul] at this
  have e2 : e * c₁ * (χ ^ g * e) = -(χ ^ g * ψ σ (η h : IntegralDualNumber E).snd) := by
    linear_combination (χ ^ g) * hcs
  rw [e2, neg_smul] at this
  rw [mul_comm (χ ^ g) e, ← this]
  abel

end
end DualNumberInvariantKernel
end PeriodModule
end
section

open PadicHodge PadicHodge.G
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace CyclotomicPeriodPowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def tz (n : ℤ) : BdR p := ((W.tU p ^ n : (BdR p)ˣ) : BdR p)

def auxChoiceValue (g : Γ p) (n : ℤ) : BdR p := W.dD p (fD p ((epsL g ^ n : (Qp p)ˣ) : Qp p))

theorem t_zpow_add (a b : ℤ) : tz p (a + b) = tz p a * tz p b := by
  simp [tz, zpow_add]

theorem chz_add_eq_mul (g : Γ p) (a b : ℤ) : auxChoiceValue g (a + b) = auxChoiceValue g a * auxChoiceValue g b := by
  simp [auxChoiceValue, zpow_add, map_mul]

theorem chz_natCast (g : Γ p) (n : ℕ) : auxChoiceValue g n = W.dD p (fD p (epsL g)) ^ n := by
  simp [auxChoiceValue, map_pow]

theorem tz_natCast (n : ℕ) : tz p n = W.dD p (W.tD p) ^ n := by
  simp [tz, W.tUnit_bdR_val]

theorem isUnit_tz (n : ℤ) : IsUnit (tz p n) := Units.isUnit _

theorem galois_t_zpow (g : Γ p) (n : ℤ) : PeriodRingGaloisLift.σR g (tz p n) = auxChoiceValue g n * tz p n := by
  have hu : Units.map (PeriodRingGaloisLift.σR g).toMonoidHom (W.tU p) =
      Units.map ((W.dD p).comp (fD p)).toMonoidHom (epsL g) * W.tU p := by
    ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul, RingHom.coe_comp,
      Function.comp_apply, W.tUnit_bdR_val]
    exact PeriodRingGaloisLift.σR_t g
  have := congrArg (fun u : (BdR p)ˣ => ((u ^ n : (BdR p)ˣ) : BdR p)) hu
  simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply] at this
  rw [tz, auxChoiceValue]
  exact this

variable {m : ℕ}

def invariantBasisMatrix (M : Matrix (Fin m) (Fin m) (BdRPlus p)) (w : Fin m → ℤ) : Matrix (Fin m) (Fin m) (BdR p) :=
  M.map (W.dD p) * Matrix.diagonal fun l => tz p (w l)

theorem isUnit_det_dmat (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) : IsUnit (invariantBasisMatrix M.val w).det := by
  rw [invariantBasisMatrix, Matrix.det_mul, Matrix.det_diagonal,
    show (M.val.map (W.dD p)).det = W.dD p M.val.det from (RingHom.map_det _ _).symm]
  refine IsUnit.mul (((Matrix.isUnit_iff_isUnit_det M.val).1 (Units.isUnit M)).map _) ?_
  exact ⟨∏ l, W.tU p ^ w l, by simp [tz]⟩

theorem galois_dmat_eq_mul_diagonal (M : Matrix (Fin m) (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (g : Γ p) :
    (invariantBasisMatrix M w).map (PeriodRingGaloisLift.σR g) =
      ((M.map (σDp g)) * Matrix.diagonal fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)).map (W.dD p) *
        Matrix.diagonal fun l => tz p (w l) := by
  rw [invariantBasisMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
    Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 1
  · ext a b; exact W.sD_d g (M a b)
  · congr 1; funext l; rw [galois_t_zpow]; rfl

theorem hR {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (σ : Sg E) (M : Matrix (Fin m) (Fin m) (BdRPlus p))
    (w : Fin m → ℤ) (A : Matrix (Fin m) (Fin m) (OE E)) (g : Γ p)
    (hg : A.map (DualNumberInvariantKernel.φσ σ) * M.map (σDp g) *
      Matrix.diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M) :
    A.map (DualNumberInvariantKernel.ψ σ) * (invariantBasisMatrix M w).map (PeriodRingGaloisLift.σR g) = invariantBasisMatrix M w := by
  rw [galois_dmat_eq_mul_diagonal, invariantBasisMatrix, ← Matrix.mul_assoc]
  congr 1
  conv_rhs => rw [← hg]
  simp only [Matrix.map_mul, Matrix.mul_assoc, Matrix.map_map]
  rfl

theorem r_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (σ : Sg E) (q : BdRPlus p) (hq : IsUnit q) (c : OE E)
    (g : Γ p) (G : ℕ) (e : ℤ)
    (hg : DualNumberInvariantKernel.φσ σ c * σDp g q * fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) = q) :
    PeriodRingGaloisLift.σR g (tz p (G - e) * W.dD p ((hq.unit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)) =
      (W.dD p (fD p (epsL g)) ^ G * DualNumberInvariantKernel.ψ σ c) *
        (tz p (G - e) * W.dD p ((hq.unit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)) := by
  set ui : BdRPlus p := ((hq.unit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)
  have h3 : q * ui = 1 := by simp [ui]
  have h1 : σDp g ui * σDp g q = 1 := by
    rw [← map_mul, mul_comm, h3, map_one]
  have key : σDp g ui = DualNumberInvariantKernel.φσ σ c * fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) * ui := by
    linear_combination (DualNumberInvariantKernel.φσ σ c * fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) * ui) * h1 -
      (σDp g ui * ui) * hg - σDp g ui * h3
  rw [map_mul, galois_t_zpow, PeriodRingGaloisLift.σR_d, key, map_mul, map_mul, ← chz_natCast]
  have : auxChoiceValue g ((G : ℤ) - e) * auxChoiceValue g e = auxChoiceValue g G := by rw [← chz_add_eq_mul]; congr 1; ring
  rw [← this]
  simp only [auxChoiceValue, DualNumberInvariantKernel.ψ, RingHom.comp_apply]
  ring

end
end CyclotomicPeriodPowers
end PeriodModule
end
section

namespace PeriodModule
namespace InitialSubsetWeightSum
noncomputable section
variable {m i : ℕ}

theorem le_subsetOrderEnum (I : Sub m i) (j : Fin i) : j.val ≤ (CauchyBinetCompoundMatrix.subsetOrderEnum I j).val := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih (Nat.lt_of_succ_lt hj)
    have h2 : CauchyBinetCompoundMatrix.subsetOrderEnum I ⟨n, Nat.lt_of_succ_lt hj⟩ < CauchyBinetCompoundMatrix.subsetOrderEnum I ⟨n + 1, hj⟩ :=
      (I.1.orderEmbOfFin I.2).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 (Fin.lt_def.1 h2))

theorem sum_eq_sum_subsetOrderEnum (I : Sub m i) (f : Fin m → ℤ) : ∑ l ∈ I.1, f l = ∑ j, f (CauchyBinetCompoundMatrix.subsetOrderEnum I j) := by
  rw [← CauchyBinetCompoundMatrix.image_univ_subsetOrderEnum I, Finset.sum_image fun a _ b _ e => CauchyBinetCompoundMatrix.subsetOrderEnum_injective I e]

theorem subsetOrderEnum_top (hi : i ≤ m) (j : Fin i) : CauchyBinetCompoundMatrix.subsetOrderEnum (CoboundaryLowerPart.top i hi) j = Fin.castLE hi j := by
  have hs : StrictMono (Fin.castLE hi) := Fin.strictMono_castLE hi
  have hm : ∀ x, Fin.castLE hi x ∈ (CoboundaryLowerPart.top i hi).1 := fun x => (CoboundaryLowerPart.mem_top i hi _).2 x.2
  exact congrFun (Finset.orderEmbOfFin_unique (CoboundaryLowerPart.top i hi).2 hm hs).symm j

theorem eq_top (hi : i ≤ m) (I : Sub m i) (h : ∀ j, CauchyBinetCompoundMatrix.subsetOrderEnum I j = Fin.castLE hi j) : I = CoboundaryLowerPart.top i hi := by
  apply Subtype.ext
  rw [← CauchyBinetCompoundMatrix.image_univ_subsetOrderEnum I, ← CauchyBinetCompoundMatrix.image_univ_subsetOrderEnum (CoboundaryLowerPart.top i hi)]
  congr 1
  funext j
  rw [h, subsetOrderEnum_top]

theorem sum_top_lt (w : Fin m → ℤ) (hw : StrictMono w) (hi : i ≤ m) (I : Sub m i) (hI : I ≠ CoboundaryLowerPart.top i hi) :
    ∑ l ∈ (CoboundaryLowerPart.top i hi).1, w l + 1 ≤ ∑ l ∈ I.1, w l := by
  rw [sum_eq_sum_subsetOrderEnum, sum_eq_sum_subsetOrderEnum]
  have hle : ∀ j, w (CauchyBinetCompoundMatrix.subsetOrderEnum (CoboundaryLowerPart.top i hi) j) ≤ w (CauchyBinetCompoundMatrix.subsetOrderEnum I j) := fun j => by
    rw [subsetOrderEnum_top]
    exact hw.monotone (Fin.le_def.2 (le_subsetOrderEnum I j))
  obtain ⟨j, hj⟩ : ∃ j, CauchyBinetCompoundMatrix.subsetOrderEnum I j ≠ Fin.castLE hi j := by
    by_contra hc
    push Not at hc
    exact hI (eq_top hi I hc)
  have hlt : w (CauchyBinetCompoundMatrix.subsetOrderEnum (CoboundaryLowerPart.top i hi) j) < w (CauchyBinetCompoundMatrix.subsetOrderEnum I j) := by
    rw [subsetOrderEnum_top]
    exact hw (lt_of_le_of_ne (Fin.le_def.2 (le_subsetOrderEnum I j)) (Ne.symm hj))
  have := Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ _, hlt⟩
  omega

end
end InitialSubsetWeightSum
end PeriodModule
end
