import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyOnPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace TraceDualHermitianForm
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation AdelicLatticeRationalPoints
theorem rat_int {r : ℚ} (h : IsIntegral ℤ (r : F)) : ∃ n : ℤ, r = n := by
  have h' : IsIntegral ℤ r := by
    have : IsIntegral ℤ (algebraMap ℚ F r) := by simpa using h
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨n, by simpa using hn.symm⟩
theorem tr_int (o : 𝓞 F) : ∃ n : ℤ, Algebra.trace ℚ F (o : F) = n := by
  have h : IsIntegral ℤ (Algebra.trace ℚ F (o : F)) := Algebra.isIntegral_trace o.isIntegral_coe
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by simpa using hn.symm⟩
theorem dual_clear (F : Type) [Field F] [NumberField F] [IsCMField F] : ∃ d : ℕ, 0 < d ∧ ∀ f : F,
    (∀ a : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (f * a) = n) → ∃ o : 𝓞 F, (d : F) * f = algebraMap (𝓞 F) F o := by
  classical
  let b := integralBasis F
  have hC : IsCompact (Set.range fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b.traceDual i)) :=
    (Set.finite_range _).isCompact
  obtain ⟨d, hd, h⟩ := exists_clear hC
  refine ⟨d, hd, fun f hf => ?_⟩
  have hi : ∀ i, ∃ o : 𝓞 F, algebraMap (𝓞 F) F o = (d : F) * b.traceDual i := fun i => by
    refine int_of_mem ?_
    simpa using h _ ⟨i, rfl⟩
  choose o ho using hi
  have hn : ∀ i, ∃ n : ℤ, b.traceDual.repr f i = n := fun i => by
    obtain ⟨n, hn⟩ := hf (RingOfIntegers.basis F i)
    refine ⟨n, ?_⟩
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hn]
    simp [b, integralBasis_apply]
  choose n hn using hn
  refine ⟨∑ i, n i • o i, ?_⟩
  conv_lhs => rw [← b.traceDual.sum_repr f]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hn, map_zsmul, ho, Rat.smul_def, zsmul_eq_mul]
  push_cast
  ring
theorem int_open : IsOpen (intAd F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  have : (intAd F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    ext z; exact mem_intAd.trans AutomorphicRepresentationsGL.mem_integralFiniteAdeles.symm
  rw [this]; exact AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄
theorem int_dvd {q : ℕ} (hq : 0 < q) {n : ℤ} {α : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hα : α ∈ intAd F) (h : (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * α) :
    (q : ℤ) ∣ n := by
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  have e : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((n : F) / q) = α := by
    refine (nat_unit hq).mul_left_cancel ?_
    rw [← h, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_div_cancel₀ _ hq', map_intCast]
  obtain ⟨o, ho⟩ := int_of_mem (e ▸ hα : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((n : F) / q) ∈ intAd F)
  obtain ⟨k, hk⟩ := rat_int (F := F) (r := (n : ℚ) / q) (by
    have : (((n : ℚ) / q : ℚ) : F) = algebraMap (𝓞 F) F o := by rw [ho]; push_cast; rfl
    rw [this]; exact o.isIntegral_coe)
  refine ⟨k, ?_⟩
  have hq2 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (n : ℚ) = q * k := by rw [← hk]; field_simp
  exact_mod_cast this
def CongInv (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : ℕ) (ρ : ℚ) : Prop := ∃ α ∈ intAd F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν = 1 + q * α
theorem approx {ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ν' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F) (g₁ g₂ : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ ρ : ℚ,
    (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g₁ ∈ intAd F ∧ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g₂ ∈ intAd F := by
  have hc : ν' ∈ closure (((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F)).range : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := h
  have hU : IsOpen {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | (z - ν') * g₁ ∈ intAd F ∧ (z - ν') * g₂ ∈ intAd F} :=
    (int_open.preimage ((continuous_id.sub continuous_const).mul continuous_const)).inter
      (int_open.preimage ((continuous_id.sub continuous_const).mul continuous_const))
  have h0 : ν' ∈ {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | (z - ν') * g₁ ∈ intAd F ∧ (z - ν') * g₂ ∈ intAd F} := by
    show (ν' - ν') * g₁ ∈ intAd F ∧ (ν' - ν') * g₂ ∈ intAd F
    rw [sub_self, zero_mul, zero_mul]
    exact ⟨zero_mem _, zero_mem _⟩
  obtain ⟨z, hz, hz2⟩ := mem_closure_iff.1 hc _ hU h0
  obtain ⟨ρ, hρ⟩ := RingHom.mem_range.1 hz2
  refine ⟨ρ, ?_⟩
  have e : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) = z := by rw [← hρ]; simp
  rw [e]; exact hz
theorem cg_of {ν ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (e : ν' * ν = 1) {q : ℕ} (hq : 0 < q) {ρ : ℚ}
    (h : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * (ν * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹) ∈ intAd F) : CongInv ν q ρ := by
  refine ⟨_, h, ?_⟩
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  have e2 : (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_inv_cancel₀ hq', map_one]
  calc _ = 1 + (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν - ν' * ν) := by rw [e]; ring
    _ = 1 + ((q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹) * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν - ν' * ν) := by
      rw [e2, one_mul]
    _ = _ := by ring
theorem cg_ne {ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : ℕ} (hq : q.Prime) {ρ : ℚ} (h : CongInv ν q ρ) : ρ ≠ 0 := by
  rintro rfl
  obtain ⟨α, hα, e⟩ := h
  have e2 : ((-1 : ℤ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * α := by
    have : (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 + q * α := by simpa using e
    push_cast
    linear_combination this
  have := int_dvd hq.pos hα e2
  have h1 : q ∣ 1 := by
    have := Int.natCast_dvd_natCast.1 (by simpa using this : (q : ℤ) ∣ ((1 : ℕ) : ℤ))
    exact this
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
theorem cg_ratio {ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : ℕ} (hq : q.Prime) {ρ ρ' : ℚ} (h : CongInv ν q ρ) (h' : CongInv ν q ρ') :
    ∃ (A : ℕ) (B : ℤ), 0 < A ∧ A.Coprime q ∧ (A : ℚ) * ρ' = B * ρ := by
  have hρ := cg_ne hq h
  obtain ⟨α, hα, e⟩ := id h
  obtain ⟨β, hβ, e'⟩ := id h'
  set r : ℚ := ρ' / ρ with hr
  have hrd : (r.den : ℚ) * ρ' = r.num * ρ := by
    have : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact Rat.mul_den_eq_num r
    rw [← this, hr]; field_simp
  refine ⟨r.den, r.num, r.den_pos, ?_, hrd⟩
  have hF : (r.den : F) * (ρ' : F) = (r.num : F) * (ρ : F) := by exact_mod_cast congrArg (fun t : ℚ => (t : F)) hrd
  have hA : (r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ' : F) = (r.num : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_intCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, ← map_mul, hF]
  have e3 : (((r.num - r.den : ℤ)) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * ((r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * β - (r.num : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * α) := by
    push_cast
    have h1 := congrArg (· * ν) hA
    simp only [mul_assoc, e, e'] at h1
    linear_combination -h1
  have hd := int_dvd hq.pos (sub_mem (mul_mem (nat_mem _) hβ) (mul_mem (intCast_mem _ _) hα)) e3
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
  intro hqd
  have hqd' : (q : ℤ) ∣ r.den := Int.natCast_dvd_natCast.2 hqd
  have hqn : (q : ℤ) ∣ r.num := by simpa using dvd_add hd hqd'
  have h2 : q ∣ r.num.natAbs := Int.natCast_dvd.1 hqn
  exact hq.one_lt.ne' (Nat.dvd_one.1 (r.reduced ▸ Nat.dvd_gcd h2 hqd))
theorem chi_close (c : UnitaryPELSetting F) {ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {ρ : ℚ} {f : F}
    (h : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f ∈ intAd F) :
    c.χ (ν' * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f) = ((Algebra.trace ℚ F ((ρ : F) * f) : ℚ) : UnitaryShimuraModels.RatModInt) := by
  have e : ν' * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((ρ : F) * f) -
      (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f := by
    rw [map_mul]; ring
  rw [e, map_sub, c.χ_rat, c.χ_int _ (mem_intAd'.1 h), sub_zero]
theorem coe_ratModInt_eq_zero_iff {t : ℚ} : (t : UnitaryShimuraModels.RatModInt) = 0 ↔ ∃ n : ℤ, t = n := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
theorem star_alg (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a
theorem herm_alg (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : star (rationalToAdelicVector y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ rationalToAdelicVector y') =
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UnitaryCusps.hermitianProduct y y') := by
  have e : UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (UnitaryLift.EvenFormMatrix Rank.r F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, Matrix.one_apply, apply_ite]
  have e2 : star (rationalToAdelicVector y) = fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UnitaryCusps.cmConjugation F (y i)) := by
    funext i; exact star_alg (y i)
  rw [e, ← rationalVector_mulVec, e2, UnitaryCusps.hermitianProduct]
  exact (RingHom.map_dotProduct (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) _ _).symm
theorem herm_nsmul (s : ℕ) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : UnitaryCusps.hermitianProduct (s • v) v' = (s : F) * UnitaryCusps.hermitianProduct v v' := by
  have : (fun i => UnitaryCusps.cmConjugation F ((s • v) i)) = (s : F) • fun i => UnitaryCusps.cmConjugation F (v i) := by
    funext i; simp [nsmul_eq_mul]
  rw [UnitaryCusps.hermitianProduct, this, smul_dotProduct, smul_eq_mul, UnitaryCusps.hermitianProduct]
theorem herm_smul (a : 𝓞 F) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : UnitaryCusps.hermitianProduct v (a • v') = (a : F) * UnitaryCusps.hermitianProduct v v' := by
  have : a • v' = (a : F) • v' := by funext i; simp [Algebra.smul_def]
  rw [UnitaryCusps.hermitianProduct, this, mulVec_smul, dotProduct_smul, smul_eq_mul, UnitaryCusps.hermitianProduct]
theorem herm_add (v v' v'' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : UnitaryCusps.hermitianProduct v (v' + v'') = UnitaryCusps.hermitianProduct v v' + UnitaryCusps.hermitianProduct v v'' := by
  rw [UnitaryCusps.hermitianProduct, mulVec_add, dotProduct_add]; rfl
theorem herm_zero (v : UnitaryLift.EvenUnitaryIndex Rank.r → F) : UnitaryCusps.hermitianProduct v 0 = 0 := by
  rw [UnitaryCusps.hermitianProduct, mulVec_zero, dotProduct_zero]
theorem psi_rat (c : UnitaryPELSetting F) (x : GUa F) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    c.D.ψ (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector v)) (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector v')) =
      c.χ (((adelicSimilitude (x⁻¹ : GUa F) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * UnitaryCusps.hermitianProduct v v')) := by
  rw [c.ψ_eq, c.eV.apply_symm_apply, c.eV.apply_symm_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    adelicSimilitude_spec, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm, herm_alg, map_mul (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
end TraceDualHermitianForm
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace RationalLatticeApproximation
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation AdelicLatticeRationalPoints TraceDualHermitianForm
theorem o_mem (a : 𝓞 F) : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a : F) ∈ intAd F := mem_intAd'.2 fun v => by
  rw [show (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a : F)) v = ((a : F) : v.adicCompletion F) from rfl,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one a
theorem dens (c : UnitaryPELSetting F) (x : GUa F) {y : c.D.V} (hy : y ∈ c.D.Λ) {N : ℕ} (hN : 0 < N) :
    ∃ v ∈ rationalLatticeSubmodule c x, ∃ z ∈ c.D.Λ, y = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector v) + N • z := by
  set X := (x⁻¹ : GUa F).1.val with hX
  set w : AdVec F := x.1.val *ᵥ c.eV y with hw
  set n' : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F)⁻¹ with hn'
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hnn : (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * n' = 1 := by
    rw [hn', ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_inv_cancel₀ hN', map_one]
  have hXw : X *ᵥ w = c.eV y := by rw [hw, mulVec_mulVec, hX, xi_x, one_mulVec]
  have h0 : (0 : AdVec F) ∈ pSet c x := (rationalLatticeSubmodule c x).zero_mem |> fun h => by
    have e : rationalToAdelicVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = 0 := by funext i; simp [rationalToAdelicVector]
    have h' : rationalToAdelicVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) ∈ pSet c x := h
    rwa [e] at h'
  have hU : IsOpen ((fun u : AdVec F => n' • (u - w)) ⁻¹' pSet c x) :=
    pSet_open.preimage ((continuous_const_smul n').comp (continuous_id.sub continuous_const))
  obtain ⟨v, hv⟩ := denseRange_rationalVector.exists_mem_open hU ⟨w, by simpa using h0⟩
  set p : AdVec F := n' • (rationalToAdelicVector v - w) with hp
  have hpp : inLat c (X *ᵥ p) := hv
  have e1 : rationalToAdelicVector v = w + N • p := by
    have : N • p = rationalToAdelicVector v - w := by
      rw [hp, ← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, hnn, one_smul]
    rw [this, add_sub_cancel]
  have e2 : c.eV.symm (X *ᵥ rationalToAdelicVector v) = y + N • c.eV.symm (X *ᵥ p) := by
    rw [e1, mulVec_add, hXw, mulVec_smul, map_add, map_nsmul, c.eV.symm_apply_apply]
  refine ⟨v, ?_, -c.eV.symm (X *ᵥ p), neg_mem hpp, ?_⟩
  · show c.eV.symm (X *ᵥ rationalToAdelicVector v) ∈ c.D.Λ
    rw [e2]
    exact add_mem hy (c.D.Λ.toAddSubmonoid.nsmul_mem hpp N)
  · rw [e2, smul_neg, add_neg_cancel_right]
theorem clear_fin {ι : Type} [DecidableEq ι] (G : Finset ι) (T : ι → F) (q : ℕ)
    (h : ∀ g ∈ G, ∃ (s : ℕ) (o : 𝓞 F), s.Coprime q ∧ (s : F) * T g = algebraMap (𝓞 F) F o) :
    ∃ s₁ : ℕ, s₁.Coprime q ∧ ∀ g ∈ G, ∃ o : 𝓞 F, (s₁ : F) * T g = algebraMap (𝓞 F) F o := by
  induction G using Finset.induction_on with
  | empty => exact ⟨1, Nat.coprime_one_left q, by simp⟩
  | insert a G ha ih =>
    obtain ⟨s', hs', h'⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
    obtain ⟨s, o, hs, ho⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨s * s', Nat.Coprime.mul_left hs hs', fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨s' * o, by rw [map_mul, ← ho]; push_cast; ring⟩
    · obtain ⟨o', ho'⟩ := h' g hg
      exact ⟨s * o', by rw [map_mul, ← ho']; push_cast; ring⟩
theorem clear_lat {L : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F)} (hL : L.FG) (cc : F) (v : UnitaryLift.EvenUnitaryIndex Rank.r → F) {q : ℕ}
    (h : ∀ v' ∈ L, ∃ (s : ℕ) (o : 𝓞 F), s.Coprime q ∧ (s : F) * (cc * UnitaryCusps.hermitianProduct v v') = algebraMap (𝓞 F) F o) :
    ∃ s₁ : ℕ, s₁.Coprime q ∧ ∀ v' ∈ L, ∃ o : 𝓞 F, (s₁ : F) * (cc * UnitaryCusps.hermitianProduct v v') = algebraMap (𝓞 F) F o := by
  classical
  obtain ⟨G, hG⟩ := hL
  obtain ⟨s₁, hs, h₁⟩ := clear_fin G (fun g => cc * UnitaryCusps.hermitianProduct v g) q fun g hg =>
    h g (hG ▸ Submodule.subset_span hg)
  refine ⟨s₁, hs, fun v' hv' => ?_⟩
  rw [← hG] at hv'
  induction hv' using Submodule.span_induction with
  | mem g hg => exact h₁ g hg
  | zero => exact ⟨0, by rw [herm_zero, map_zero]; simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨o, ho⟩ := ha
    obtain ⟨o', ho'⟩ := hb
    exact ⟨o + o', by rw [herm_add, map_add, ← ho, ← ho']; ring⟩
  | smul a b _ hb =>
    obtain ⟨o, ho⟩ := hb
    exact ⟨a * o, by rw [herm_smul, map_mul, ← ho]; show _ = (a : F) * _; ring⟩
theorem fg_lat (c : UnitaryPELSetting F) (x : GUa F) : (rationalLatticeSubmodule c x).FG := by
  have := fg_core c x
  rwa [show Submodule.span (𝓞 F) (rationalLatticeSet c x) = rationalLatticeSubmodule c x from Submodule.span_eq (rationalLatticeSubmodule c x)] at this
theorem xi_ne (c : UnitaryPELSetting F) : c.ξ ≠ 0 := fun h => by
  have := c.ξ_im (Classical.arbitrary _)
  simp [h] at this
theorem uniAt_lat (c : UnitaryPELSetting F) (x : GUa F) {d : ℕ}
    (hD : ∀ f : F, (∀ a : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (f * a) = n) → ∃ o : 𝓞 F, (d : F) * f = algebraMap (𝓞 F) F o)
    {q : ℕ} (hq : q.Prime) (hdq : d.Coprime q) : UnitaryCusps.UniAt (rationalLatticeSubmodule c x) q := by
  set n := adelicSimilitude (x⁻¹ : GUa F) with hn
  set ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ((n : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hν'
  set ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F := (((n⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hν
  have e : ν' * ν = 1 := by
    have := congrArg Subtype.val n.mul_inv
    exact this
  have hQ : ∀ g : AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∃ ρ : ℚ, CongInv ν q ρ ∧ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g ∈ intAd F := fun g => by
    obtain ⟨ρ, h1, h2⟩ := approx (n : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 g (ν * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹)
    exact ⟨ρ, cg_of e hq.pos h2, h1⟩
  obtain ⟨ρ₀, h₀, -⟩ := hQ 0
  have hρ₀ : (ρ₀ : F) ≠ 0 := by exact_mod_cast cg_ne hq h₀
  refine ⟨(ρ₀ : F) * c.ξ, mul_ne_zero hρ₀ (xi_ne c), fun v => ⟨?_, fun hall => ?_⟩⟩
  · rintro ⟨s, hs, hsv⟩ v' hv'
    set h := UnitaryCusps.hermitianProduct v v' with hh
    obtain ⟨ρ, hρ, hcl⟩ := hQ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * ((s : F) * h)))
    have hdual : ∀ a : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F ((ρ : F) * (c.ξ * ((s : F) * h)) * a) = m := fun a => by
      have hp := (c.D.perf _).1 hsv _ ((rationalLatticeSubmodule c x).smul_mem a hv')
      rw [psi_rat, herm_nsmul, herm_smul, ← hh] at hp
      have e3 : c.ξ * ((s : F) * ((a : F) * h)) = c.ξ * ((s : F) * h) * a := by ring
      have hc2 : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * ((s : F) * ((a : F) * h))) ∈ intAd F := by
        rw [e3, map_mul, ← mul_assoc]
        exact mul_mem hcl (o_mem a)
      rw [← hn, chi_close c hc2, coe_ratModInt_eq_zero_iff, e3, ← mul_assoc] at hp
      exact hp
    obtain ⟨o, ho⟩ := hD _ hdual
    obtain ⟨A, B, hA, hAq, hAB⟩ := cg_ratio hq hρ h₀
    have hABF : (A : F) * (ρ₀ : F) = (B : F) * (ρ : F) := by
      exact_mod_cast congrArg (fun t : ℚ => (t : F)) hAB
    refine ⟨d * s * A, B • o, Nat.Coprime.mul_left (Nat.Coprime.mul_left hdq hs) hAq, ?_⟩
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    linear_combination ((d : F) * s * c.ξ * h) * hABF + (B : F) * ho
  · obtain ⟨s₁, hs₁, hs⟩ := clear_lat (fg_lat c x) _ v hall
    obtain ⟨ρ, hρ, hcl⟩ := hQ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ₀ : F)⁻¹)
    obtain ⟨A, B, hA, hAq, hAB⟩ := cg_ratio hq h₀ hρ
    have hABF : (A : F) * (ρ : F) = (B : F) * (ρ₀ : F) := by
      exact_mod_cast congrArg (fun t : ℚ => (t : F)) hAB
    refine ⟨s₁ * A, Nat.Coprime.mul_left hs₁ hAq, ?_⟩
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector ((s₁ * A) • v)) ∈ c.D.Λ
    refine (c.D.perf _).2 fun y' hy' => ?_
    obtain ⟨N, hN, hNy⟩ := c.D.tors (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector ((s₁ * A) • v)))
    obtain ⟨v', hv', z, hz, rfl⟩ := dens c x hy' hN
    have h2 := (c.D.perf _).1 hNy z hz
    rw [map_nsmul, AddMonoidHom.nsmul_apply] at h2
    rw [map_add, map_nsmul, h2, add_zero, psi_rat, herm_nsmul, ← hn]
    obtain ⟨o, ho⟩ := hs v' hv'
    set h := UnitaryCusps.hermitianProduct v v' with hh
    have hf : c.ξ * (((s₁ * A : ℕ) : F) * h) = (ρ₀ : F)⁻¹ * algebraMap (𝓞 F) F (A • o) := by
      rw [nsmul_eq_mul, map_mul, map_natCast, ← ho]
      push_cast
      field_simp
    have hc2 : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * (((s₁ * A : ℕ) : F) * h)) ∈ intAd F := by
      rw [hf, map_mul, ← mul_assoc]
      exact mul_mem hcl (o_mem _)
    rw [chi_close c hc2, coe_ratModInt_eq_zero_iff]
    obtain ⟨m, hm⟩ := tr_int (B • o)
    refine ⟨m, ?_⟩
    rw [← hm]
    congr 1
    show _ = algebraMap (𝓞 F) F (B • o)
    rw [map_zsmul, zsmul_eq_mul, ← ho]
    push_cast
    linear_combination ((s₁ : F) * c.ξ * h) * hABF
end RationalLatticeApproximation
theorem SG.rational_inter_adelicLattice_isLattice : IwahoriModel.SG.RationalLatticeProperties := by
  intro F _ _ _ c
  obtain ⟨d, hd, hD⟩ := TraceDualHermitianForm.dual_clear F
  refine ⟨d + 1, fun x => ⟨AdelicLatticeRationalPoints.rationalLatticeSubmodule c x, rfl, RationalLatticeApproximation.fg_lat c x, ?_, fun q hq hle => ?_, fun y hy N hN => ?_⟩⟩
  · have := AdelicLatticeRationalPoints.span_core c x
    rwa [show Submodule.span (𝓞 F) (rationalLatticeSet c x) = AdelicLatticeRationalPoints.rationalLatticeSubmodule c x from Submodule.span_eq (AdelicLatticeRationalPoints.rationalLatticeSubmodule c x)] at this
  · refine RationalLatticeApproximation.uniAt_lat c x hD hq ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    exact fun h => absurd (Nat.le_of_dvd hd h) (by omega)
  · exact RationalLatticeApproximation.dens c x hy hN
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace DiagonalUnitaryReduction
open _root_.ModularityOverCMFields.PGLTwoReductionCM (Bd)
open _root_.UnitaryCusps.AdelicSiegelSets

def dgU {R : Type} [CommRing R] (x : Rˣ) : GL (UnitaryLift.EvenUnitaryIndex Rank.r) R where
  val := diagonal (Sum.elim (fun _ => 1) (fun _ => (x : R)))
  inv := diagonal (Sum.elim (fun _ => 1) (fun _ => ((x⁻¹ : Rˣ) : R)))
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rcases i with i | i <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rcases i with i | i <;> simp

theorem diagonal_similitude_form {R : Type} [CommRing R] [StarRing R] (x : Rˣ) (hx : star (x : R) = x) :
    (dgU x).valᴴ * UnitaryLift.EvenFormMatrix Rank.r R * (dgU x).val = (x : R) • UnitaryLift.EvenFormMatrix Rank.r R := by
  have e : (dgU x).val = diagonal (Sum.elim (fun _ => 1) (fun _ => (x : R))) := rfl
  rw [e, diagonal_conjTranspose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, hx, mul_comm]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem star_rat (c : ℚ) : star (c : F) = (c : F) := map_ratCast (starRingEnd F) c

def dQ (c : ℚ) (hc : 0 < c) : IwahoriModel.GUq F :=
  ⟨dgU (Units.mk0 (c : F) (by exact_mod_cast hc.ne')), c, hc, diagonal_similitude_form _ (star_rat c)⟩

theorem adelicSimilitude_dQ (c : ℚ) (hc : 0 < c) :
    IwahoriModel.AdelicSimilitudeCharacter.adelicSimilitude (IwahoriModel.AdelicSimilitudeCharacter.iotaMap (dQ (F := F) c hc)) = IwahoriModel.AdelicSimilitudeCharacter.qUnit c hc.ne' :=
  IwahoriModel.AdelicSimilitudeCharacter.adelicSimilitude_eq _ _ (IwahoriModel.AdelicSimilitudeCharacter.rat_sim (dQ c hc).1 c (diagonal_similitude_form _ (star_rat c)))

theorem sim_star {g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F}
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = x • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : star x = x := by
  have hS : (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F))ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose]; simp
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS, ← Matrix.mul_assoc, h,
    conjTranspose_smul, hS] at e
  have := congrFun (congrFun e (Sum.inl ⟨0, Rank.pos⟩)) (Sum.inr ⟨0, Rank.pos⟩)
  simpa [UnitaryLift.EvenFormMatrix] using this.symm

theorem lift_fin (h : GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hh : h.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * h.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∃ g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)), finPart g.1 = h := by
  classical
  let G : Matrix BlockIndex₅ BlockIndex₅ (AdeleRingProduct F) := fun i j =>
    ((fun _ => if i = j then 1 else 0, fun _ => if i = j then 1 else 0), h.val i j)
  have hC : ∀ w : InfinitePlace F, G.map (infinitePlaceHom w) = 1 := fun w => by
    ext i j
    show (if i = j then (1 : ℂ) else 0) = (1 : Matrix BlockIndex₅ BlockIndex₅ ℂ) i j
    rw [Matrix.one_apply]
  have hF : G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = h.val := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]; rfl
  have hG : G * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F) * Gᴴ = UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F) := by
    refine Matrix.ext fun i j => ?_
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => absurd (cplx w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (fun w => ?_) ?_
    · have e := congrArg (fun M => M i j) (map_star_mul (infinitePlaceHom w.1) (infinitePlaceHom_star w.1) G (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)))
      simp only [hC, splitForm_map_infinitePlaceHom, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at e
      have e2 := congrArg (fun M => M i j) (splitForm_map_infinitePlaceHom (F := F) w.1)
      exact e.trans e2.symm
    · have e3 : Gᴴ.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ := by
        ext a b; rfl
      have e4 : (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
      have e : (G * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F) * Gᴴ).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
          (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
        rw [Matrix.map_mul, Matrix.map_mul, e3, hF, e4, hh]
      exact congrArg (fun M => M i j) e
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self G hG, ?_⟩
  exact Units.ext hF

theorem mem_rationalSimilitude_of_unitary {γ : GL BlockIndex₅ F} (h : IsUni γ) : γ ∈ IwahoriModel.GUq F := by
  refine ⟨1, one_pos, ?_⟩
  have : γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val = UnitaryLift.EvenFormMatrix Rank.r F := h
  simpa using this

end DiagonalUnitaryReduction
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace DiagonalUnitaryReduction
open _root_.UnitaryCusps.AdelicSiegelSets
open _root_.IwahoriModel.AdelicSimilitudeCharacter (adelicSimilitude iotaMap qUnit)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def dE (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) (h : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : IwahoriModel.GUa F :=
  ⟨dgU (Units.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype.toMonoidHom e), e, diagonal_similitude_form _ h⟩

theorem diagonal_mem_congruence_one_of_unit (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) (h : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h1 : ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) (h2 : (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) :
    (dE e h).1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex Rank.r) 1 := by
  classical
  refine ⟨fun i j => ModularityOverCMFields.PGLTwoReductionCM.Bd_one ?_, fun i j => ModularityOverCMFields.PGLTwoReductionCM.Bd_one ?_⟩
  · show diagonal (Sum.elim (fun _ => 1) (fun _ => ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F
    rw [diagonal_apply]
    split_ifs
    · rcases i with i | i
      · exact one_mem _
      · exact h1
    · exact zero_mem _
  · show diagonal (Sum.elim (fun _ => 1) (fun _ => (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F
    rw [diagonal_apply]
    split_ifs
    · rcases i with i | i
      · exact one_mem _
      · exact h2
    · exact zero_mem _

theorem to_uni (g : IwahoriModel.GUa F) : ∃ (δ : IwahoriModel.GUq F) (k : IwahoriModel.GUa F) (h : IwahoriModel.GUa F),
    k.1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex Rank.r) 1 ∧ g = iotaMap δ * h * k ∧
    h.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * h.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨c, hc, e, hν, h1, h2⟩ := sim_dec (adelicSimilitude g)
  have hS : star ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := sim_star (IwahoriModel.AdelicSimilitudeCharacter.adelicSimilitude_spec g)
  have hCs : star ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    sim_star (IwahoriModel.AdelicSimilitudeCharacter.rat_sim (dQ c hc).1 c (diagonal_similitude_form _ (star_rat c)))
  have hes : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    have hv : ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      rw [hν]; rfl
    have hu : IsUnit ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
      (Units.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype.toMonoidHom (qUnit (F := F) c hc.ne')).isUnit
    rw [hv, star_mul', hCs] at hS
    exact hu.mul_left_cancel hS
  have hsE : adelicSimilitude (dE e hes) = e := IwahoriModel.AdelicSimilitudeCharacter.adelicSimilitude_eq _ _ (diagonal_similitude_form _ hes)
  set h : IwahoriModel.GUa F := (iotaMap (dQ c hc))⁻¹ * g * (dE e hes)⁻¹ with hh
  have hs : adelicSimilitude h = 1 := by
    rw [hh, map_mul, map_mul, map_inv, map_inv, adelicSimilitude_dQ, hsE, hν]
    group
  refine ⟨dQ c hc, dE e hes, h, diagonal_mem_congruence_one_of_unit e hes h1 h2, by rw [hh]; group, ?_⟩
  have := IwahoriModel.AdelicSimilitudeCharacter.adelicSimilitude_spec h
  rw [hs] at this
  exact (IwahoriModel.AdelicSimilitudeCharacter.swap_iff _).2 (by simpa using this)

end DiagonalUnitaryReduction

theorem DiagonalUnitaryReduction.finRed : IwahoriModel.FinRed := by
  classical
  intro F _ _ _ hU
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg F BlockIndex₅ (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)) (UnitaryWhittaker.unitaryDatumH F Rank.r) hU
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  let C : Set (GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := (fun p : GL BlockIndex₅ (AdeleRingProduct F) × GL BlockIndex₅ (AdeleRingProduct F) => UnitaryCusps.AdelicSiegelSets.finPart p.1 * UnitaryCusps.AdelicSiegelSets.finPart p.2) ''
    ((Subtype.val '' Ω) ×ˢ (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F BlockIndex₅ : Set (GL BlockIndex₅ (AdeleRingProduct F))))
  have hC : IsCompact C := ((hΩ.1.image continuous_subtype_val).prod (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (UnitaryCusps.AdelicSiegelSets.archimedeanPlaceAlgHom w0))).image
    ((UnitaryCusps.AdelicSiegelSets.continuous_finPart₂.comp continuous_fst).mul (UnitaryCusps.AdelicSiegelSets.continuous_finPart₂.comp continuous_snd))
  obtain ⟨d, hd, hCd⟩ := DiagonalUnitaryReduction.isCompact_subset_bounded_denominators C hC
  refine ⟨d * 1, by simpa using hd, fun g => ?_⟩
  obtain ⟨δ, k, h, hk1, hg, hu⟩ := DiagonalUnitaryReduction.to_uni g
  obtain ⟨G, hG⟩ := DiagonalUnitaryReduction.lift_fin h.1 hu
  obtain ⟨γ', hγ', t, ω, hω, a, k', hk', he, ha, hcone⟩ := hcov G
  obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hγ')
  have hk'' : k'.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F BlockIndex₅ := Subgroup.mem_subgroupOf.1 hk'
  have hγu : IsUni γ := by
    apply UnitaryCusps.AdelicSiegelSets.uni_of_place γ w0
    have := UnitaryCusps.AdelicSiegelSets.adelicMatrixAtPlace_preserves_splitForm w0 γ'
    rwa [← hγ, UnitaryCusps.AdelicSiegelSets.adelicMatrixAtPlace_rational] at this
  have hfin : IwahoriModel.rationalToAdelicGL₂ γ * h.1 ∈ C := by
    refine ⟨(ω.1, k'.1), ⟨⟨ω, hω, rfl⟩, hk''⟩, ?_⟩
    have e := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct F)) => UnitaryCusps.AdelicSiegelSets.finPart x.1) he
    simp only [Subgroup.coe_mul, map_mul, hG, mul_one, UnitaryCusps.AdelicSiegelSets.finPart_diagonal_exp ha] at e
    show UnitaryCusps.AdelicSiegelSets.finPart ω.1 * UnitaryCusps.AdelicSiegelSets.finPart k'.1 = IwahoriModel.rationalToAdelicGL₂ γ * h.1
    rw [← e, ← hγ]; rfl
  refine ⟨γ * δ.1⁻¹, (IwahoriModel.GUq F).mul_mem (DiagonalUnitaryReduction.mem_rationalSimilitude_of_unitary hγu) ((IwahoriModel.GUq F).inv_mem δ.2), ?_⟩
  have e : IwahoriModel.rationalToAdelicGL₂ (γ * δ.1⁻¹) * g.1 = (IwahoriModel.rationalToAdelicGL₂ γ * h.1) * k.1 := by
    have e1 : g.1 = IwahoriModel.rationalToAdelicGL₂ δ.1 * h.1 * k.1 := congrArg Subtype.val hg
    have e2 : IwahoriModel.rationalToAdelicGL₂ (γ * δ.1⁻¹) = IwahoriModel.rationalToAdelicGL₂ γ * (IwahoriModel.rationalToAdelicGL₂ δ.1)⁻¹ := by simp only [IwahoriModel.rationalToAdelicGL₂, map_mul, map_inv]
    rw [e1, e2]; group
  rw [e]
  exact ModularityOverCMFields.PGLTwoReductionCM.mul_mem_CB_mul (hCd hfin) hk1

end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (Reps SplitsCompletelyIn)
open IwahoriModel.SG.CongruenceSubgroupPowers
theorem fullK : FullLevelSubgroups := by
  intro k _ _ D n t p e hn ht hp h h3 hpn
  have hd : n ∣ n * p ^ e := Dvd.intro _ rfl
  have hK : ∀ a, a ∈ (principalLevelOfType D (n * p ^ e) t h3 ht).K ↔ a ∈ IwahoriModel.SG.CongruenceSubgroupPowers.principalCongruenceStabiliser D (n * p ^ e) := fun a => mem_lev h3 ht
  have hK0 : ∀ a, a ∈ (principalLevelOfType D n t hn ht).K ↔ a ∈ IwahoriModel.SG.CongruenceSubgroupPowers.principalCongruenceStabiliser D n := fun a => mem_lev hn ht
  refine ⟨?_, fun a ha => (hK0 a).2 (principalCongruenceStabiliser_anti hd ((hK a).1 ha)), fun a ha x hx => ?_, fun a ha => ?_⟩
  · ext a
    exact (show a ∈ _ ↔ a ∈ IwahoriModel.SG.CongruenceSubgroupPowers.principalCongruenceStabiliser D (n * p ^ e) from mem_full hn ht h hd).trans (hK a).symm
  · exact (hK _).2 (normal ((hK0 a).1 ha) ((hK x).1 hx))
  · exact (hK _).2 (pow_pow_mem hpn ((hK0 a).1 ha) e)
namespace PlacesOverCount
variable {F : Type} [Field F] [NumberField F]
theorem mem_over {l : ℕ} (pl : l.Prime) (w : Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) :
    w.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := by
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have : Fact l.Prime := ⟨pl⟩
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  rw [IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 F)]
  refine ⟨w.isPrime, ⟨hM.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) ?_⟩⟩
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  simpa using hw
theorem of_over {l : ℕ} (pl : l.Prime) {P : Ideal (𝓞 F)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F)) :
    ∃ w : Pl F, w.asIdeal = P ∧ (l : 𝓞 F) ∈ w.asIdeal := by
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have : Fact l.Prime := ⟨pl⟩
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  obtain ⟨h1, h2⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 F)).1 hP
  have hl : (l : 𝓞 F) ∈ P := by
    have : (l : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 F)) := by
      show (l : ℤ) ∈ Ideal.under ℤ P
      rw [← h2.over]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hb : P ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot] at hl
    exact pl.ne_zero (by exact_mod_cast hl)
  exact ⟨⟨P, h1, hb⟩, rfl, hl⟩
theorem ramificationIdx_mul_inertiaDeg_eq_one {l : ℕ} (pl : l.Prime) (hs : SplitsCompletelyIn F l) {P : Ideal (𝓞 F)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F)) :
    Ideal.ramificationIdx' (Ideal.span {(l : ℤ)}) P * Ideal.inertiaDeg' (Ideal.span {(l : ℤ)}) P = 1 := by
  have : Fact l.Prime := ⟨pl⟩
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  obtain ⟨w, rfl, hw⟩ := of_over pl hP
  obtain ⟨hc, hv⟩ := hs w hw
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have hm : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(l : ℤ)}) = Ideal.span {(l : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hiv : w.intValuation (l : 𝓞 F) = WithZero.exp (-1 : ℤ) := by
    rw [← hv]
    have e2 : Valued.v (algebraMap F (Fv F w) (((l : 𝓞 F)) : F)) = w.intValuation (l : 𝓞 F) :=
      (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (((l : 𝓞 F)) : F)).trans
        (w.valuation_of_algebraMap (l : 𝓞 F))
    rw [show algebraMap F (Fv F w) (((l : 𝓞 F)) : F) = (l : Fv F w) by simp] at e2
    exact e2.symm
  have he : Ideal.ramificationIdx' (Ideal.span {(l : ℤ)}) w.asIdeal = 1 := by
    refine Ideal.ramificationIdx'_spec ?_ ?_
    · rw [hm, pow_one, Ideal.span_singleton_le_iff_mem]; exact hw
    · rw [hm, Ideal.span_singleton_le_iff_mem, ← w.intValuation_le_pow_iff_mem, hiv]
      intro h
      have := WithZero.exp_le_exp.1 h
      norm_num at this
  have : w.asIdeal.LiesOver (Ideal.span {(l : ℤ)}) := ((IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 F)).1 hP).2
  have hf : Ideal.inertiaDeg' (Ideal.span {(l : ℤ)}) w.asIdeal = 1 := by
    have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (Ideal.span {(l : ℤ)})
      (Ideal.span_singleton_prime (by simp [pl.ne_zero]) |>.2 (Nat.prime_iff_prime_int.1 pl)) hne
    have e1 : Ideal.absNorm w.asIdeal = l := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc
    have e2 : Ideal.absNorm (Ideal.span {(l : ℤ)}) = l := by simp
    rw [e1, e2] at e
    exact Nat.pow_right_injective pl.two_le (by simpa using e.symm)
  rw [he, hf]
theorem card_over {l : ℕ} (pl : l.Prime) (hs : SplitsCompletelyIn F l) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F)).card = Module.finrank ℚ F := by
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have : Fact l.Prime := ⟨pl⟩
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  rw [← Ideal.sum_ramification_inertia (𝓞 F) ℚ F hne, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun P hP => (ramificationIdx_mul_inertiaDeg_eq_one pl hs hP).symm
theorem natCast_mem_conjPlace [IsCMField F] (w : Pl F) {p : ℕ} (h : (p : 𝓞 F) ∈ w.asIdeal) : (p : 𝓞 F) ∈ (UnitaryLift.cP w).asIdeal := by
  show (IsCMField.ringOfIntegersComplexConj F) (p : 𝓞 F) ∈ w.asIdeal
  rwa [map_natCast]
end PlacesOverCount
open PlacesOverCount in
theorem repsCard : RepsCard := by
  intro F _ _ _ l ι _ w pl hs hr
  classical
  let f : ι × Bool → Pl F := fun x => cond x.2 (w x.1) (UnitaryLift.cP (w x.1))
  have hl : ∀ x, (l : 𝓞 F) ∈ (f x).asIdeal := fun x => by
    rcases x with ⟨v, b⟩
    cases b
    · exact natCast_mem_conjPlace _ (hr.1 v).1
    · exact (hr.1 v).1
  have hv : ∀ x, f x = w x.1 ∨ f x = UnitaryLift.cP (w x.1) := fun x => by
    rcases x with ⟨v, b⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  have inj : Function.Injective f := fun x y e => by
    obtain ⟨v, -, hu⟩ := hr.2 (f x) (hl x)
    have h1 := (hu x.1 (hv x))
    have h2 := (hu y.1 (e ▸ hv y))
    have h12 : x.1 = y.1 := h1.trans h2.symm
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    obtain rfl : a = a' := h12
    have hn := (hr.1 a).2
    cases b <;> cases b' <;> first | rfl | exact absurd e hn | exact absurd e.symm hn
  have hc : (Finset.univ.image fun x => (f x).asIdeal) =
      IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_over pl _ (hl x)
    · intro hP
      obtain ⟨u, rfl, hu⟩ := of_over pl hP
      obtain ⟨v, h, -⟩ := hr.2 u hu
      rcases h with h | h
      · exact ⟨(v, true), by rw [h]; rfl⟩
      · exact ⟨(v, false), by rw [h]; rfl⟩
  have e := card_over pl hs
  rw [← hc, Finset.card_image_of_injective _ (fun a b h => inj (IsDedekindDomain.HeightOneSpectrum.ext h)),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, IsTotallyComplex.finrank] at e
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
  omega
end IwahoriModel
end
end
