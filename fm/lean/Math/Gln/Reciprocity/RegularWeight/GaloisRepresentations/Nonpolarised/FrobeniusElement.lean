import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AdjointUnipotent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.WeilDeligneTrivialLFactor
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedForms
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace CharacterEigenvalueUnitRoot
open DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem root_of_eig {A : Matrix (Fin 2) (Fin 2) (Ql p)} {v : Fin 2 → Ql p} {a : Ql p} (hv : v ≠ 0)
    (h : A *ᵥ v = a • v) : A.charpoly.IsRoot a := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h, Matrix.scalar_apply, sub_eq_zero]
  ext i; simp

theorem chi_pow {M : Fld} {χ : G → (Ql p)ˣ} (hχ : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b)
    (h1 : χ 1 = 1) {x : G} (hx : x ∈ Gal M) : ∀ n : ℕ, χ (x ^ n) = χ x ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, hχ _ ((Gal M).pow_mem hx n) _ hx, chi_pow hχ h1 hx n, pow_succ]

theorem norm_unit_root {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) : ‖z‖ = 1 := by
  have : ‖z‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).mp this

end CharacterEigenvalueUnitRoot
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace CharacterPurity
open DeRhamReciprocity.F CharacterEigenvalueUnitRoot
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem unit_one {χ : G → (Ql p)ˣ} {v : Fin 2 → Ql p} (hv : v ≠ 0) {x : G} (h : v = (χ x : Ql p) • v) : χ x = 1 := by
  have h2 : ((χ x : Ql p) - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv))

theorem pure_chi (bas : RegularReciprocity.Basic) (ι : Ql p ≃+* ℂ) {M : Fld} {P : Ideal Zb} (hP : P.IsMaximal)
    {Y : Rep 2 (Ol p)} {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ} (hv : v ≠ 0)
    (hχ : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b)
    (eig : ∀ g ∈ Gal M, (gen Y g).val *ᵥ v = (χ g : Ql p) • v) (hnz : ¬ InertiaImageInfinite M P Y) (hpur : IsPureOfWeightAt ι M P Y 1) :
    ∃ NP : Fld, M ≤ NP ∧ FiniteDimensional ℚ NP ∧ ∀ K : Fld, FiniteDimensional ℚ K → NP ≤ K →
      ∀ g, IsFrob K P g → ‖ι (χ g : Ql p)‖ ^ 2 = ((GaloisComparison.qq K P : ℕ) : ℝ)⁻¹ := by
  obtain ⟨NP, hMN, hNf, hroot⟩ := hpur
  have hnz' := hnz
  simp only [InertiaImageInfinite, not_forall, not_exists, not_and, not_not] at hnz'
  obtain ⟨N0, hN0f, htriv⟩ := hnz'
  have h1 : χ 1 = 1 := by
    have h := hχ 1 (Gal M).one_mem 1 (Gal M).one_mem
    rw [one_mul] at h; exact mul_eq_left.mp h.symm
  refine ⟨NP, hMN, hNf, fun K hK hNK g hg => ?_⟩
  have hF := (bas.frob NP hNf).1 P hP
  have hFK := (bas.frob K hK).1 P hP
  obtain ⟨f, hf⟩ := hF.2.2.2.1
  have hdiv := hF.2.2.2.2.1 K hK hNK
  have hu : g⁻¹ * f ^ (RegularReciprocity.resDeg K P / RegularReciprocity.resDeg NP P) ∈ Ine P := hdiv.2 f g hf hg
  have hfM : f ∈ Gal M := ((bas.gal.1 M NP).1.mpr hMN) hf.1
  have hgM : g ∈ Gal M := ((bas.gal.1 M K).1.mpr (hMN.trans hNK)) hg.1
  set d := RegularReciprocity.resDeg K P / RegularReciprocity.resDeg NP P
  set u := g⁻¹ * f ^ d
  have huM : u ∈ Gal M := (Gal M).mul_mem ((Gal M).inv_mem hgM) ((Gal M).pow_mem hfM d)
  obtain ⟨i, -, hi, hi0⟩ := hroot f hf (χ f : Ql p) (root_of_eig hv (eig f hfM))
  rw [hi0 hnz] at hi
  obtain ⟨m, hm0, hmN⟩ := TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor.pow_mem_gal hN0f u
  have hYm : Y (u ^ m) = 1 := htriv (u ^ m) ⟨⟨(Ine P).pow_mem hu m, (Gal M).pow_mem huM m⟩, hmN⟩
  have hχm : χ (u ^ m) = 1 := by
    have := eig (u ^ m) ((Gal M).pow_mem huM m)
    rw [gen, hYm, map_one, Units.val_one, Matrix.one_mulVec] at this
    exact unit_one hv this
  rw [chi_pow hχ h1 huM] at hχm
  have hnu : ‖ι (χ u : Ql p)‖ = 1 := norm_unit_root hm0 (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hχm, Units.val_one, map_one])
  have hfd : f ^ d = g * u := by simp [u]
  have hχfd : χ f ^ d = χ g * χ u := by rw [← chi_pow hχ h1 hfM, hfd, hχ g hgM u huM]
  have hng : ‖ι (χ g : Ql p)‖ = ‖ι (χ f : Ql p)‖ ^ d := by
    have := congrArg (fun z : (Ql p)ˣ => ‖ι (z : Ql p)‖) hχfd
    simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow, Units.val_mul, map_mul, norm_mul, hnu, mul_one] at this
    exact this.symm
  have hq : GaloisComparison.qq K P = GaloisComparison.qq NP P ^ d := by
    show DworkFamily.St.qN K P = DworkFamily.St.qN NP P ^ d
    rw [hFK.2.1, hF.2.1, ← pow_mul, Nat.mul_div_cancel' hdiv.1]
  rw [hng, ← pow_mul, mul_comm, pow_mul, hi, hq]
  push_cast
  rw [Real.rpow_neg_one, inv_pow]

end CharacterPurity
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace CharacterTwistEigenvalue
open DeRhamReciprocity.F CharacterEigenvalueUnitRoot CharacterPurity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem max_over {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem smul_max' (s : G) {P : Ideal Zb} (hP : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

theorem nat_mem_smul (s : G) {P : Ideal Zb} {q : ℕ} (h : (q : Zb) ∈ P) : (q : Zb) ∈ s • P := by
  have h2 := Ideal.smul_mem_pointwise_smul s (q : Zb) P h
  have e : s • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb s) q
  rwa [e] at h2

theorem chi_mul_eig {M : Fld} {Y : Rep 2 (Ol p)} (hY : IsHom (Gal M) Y) {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ}
    (hv : v ≠ 0) (eig : ∀ g ∈ Gal M, (gen Y g).val *ᵥ v = (χ g : Ql p) • v) :
    ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b := by
  intro a ha b hb
  have h := eig (a * b) ((Gal M).mul_mem ha hb)
  rw [gen, hY a ha b hb, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at h
  have hb' := eig b hb
  have ha' := eig a ha
  simp only [gen] at hb' ha'
  rw [hb', Matrix.mulVec_smul, ha', smul_smul] at h
  exact Units.ext (smul_left_injective (Ql p) hv h.symm) |>.trans (by rw [mul_comm])

end CharacterTwistEigenvalue
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace ConjugateGoodPlaces
open DeRhamReciprocity.F CharacterEigenvalueUnitRoot CharacterPurity CharacterTwistEigenvalue
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem good_place {U : Set (Ideal Zb)} (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P) (c : G) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ P ∉ U ∧ (c • P).IsMaximal ∧ (p : Zb) ∉ c • P ∧ c • P ∉ U := by
  obtain ⟨B, hB⟩ := hU
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (B.sup id + p + 1)
  obtain ⟨P, hP, hlP⟩ := max_over hl
  have hpr : p.Prime := Fact.out
  have hlB : l ∉ B := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  have off : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → (p : Zb) ∉ Q ∧ Q ∉ U := by
    intro Q hQ hlQ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := CharactersWithLocalConditions.prime_unique hQ.ne_top hl hpr hlQ h; omega
    · have h2 := hB Q h
      simp only [Off, not_forall] at h2
      obtain ⟨q, hq, hqp, hqQ⟩ := h2
      exact hlB (CharactersWithLocalConditions.prime_unique hQ.ne_top hl hqp hlQ (not_not.mp hqQ) ▸ hq)
  have hP' := smul_max' c hP
  exact ⟨P, hP, (off P hP hlP).1, (off P hP hlP).2, hP', (off _ hP' (nat_mem_smul c hlP)).1,
    (off _ hP' (nat_mem_smul c hlP)).2⟩

theorem good_core (bas : RegularReciprocity.Basic) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (enz : CurveWithPrescribedPoles.ENz) (epur : CurveWithPrescribedPoles.EllipticPurityWeightOne)
    (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W)
    (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) (L : LineCharacterDeRham.Line p M U W e ρ v χ)
    (ι : Ql p ≃+* ℂ) (N : Fld) (hN : FiniteDimensional ℚ N) (hMN : M ≤ N) :
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = Q⁻¹ ∧ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹ := by
  have hrep := (((existenceProperty M W L.curveCondition.ovr).2.2.2.2 p).2 e ρ L.tate).2.1
  have hχ := chi_mul_eig hrep.1 L.nz L.eig
  obtain ⟨c, hc⟩ := bas.cm.1
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right (bas.cm.2.1 c hc).1
  obtain ⟨P, hP, hpP, hPU, hP', hpP', hPU'⟩ := good_place (p := p) L.plc.fin c
  have nz1 : ¬ InertiaImageInfinite M P (EllipticTateModule.du ρ) := fun h =>
    hPU ((enz p M U W e ρ L.fd L.plc L.ne L.curveCondition L.tate P hP hpP).mp h)
  have nz2 : ¬ InertiaImageInfinite M (c • P) (EllipticTateModule.du ρ) := fun h =>
    hPU' ((enz p M U W e ρ L.fd L.plc L.ne L.curveCondition L.tate _ hP' hpP').mp h)
  obtain ⟨N1, -, hN1, h1⟩ := pure_chi bas ι hP L.nz hχ L.eig nz1
    (epur p ι M U W e ρ L.fd L.plc L.ne L.curveCondition L.tate P hP hpP)
  obtain ⟨N2, -, hN2, h2⟩ := pure_chi bas ι hP' L.nz hχ L.eig nz2
    (epur p ι M U W e ρ L.fd L.plc L.ne L.curveCondition L.tate _ hP' hpP')
  have hX : RegularReciprocity.IsFiniteOverRat (N ⊔ N1 ⊔ N2) := (bas.gal.1 _ _).2.2.1 ((bas.gal.1 _ _).2.2.1 hN hN1) hN2
  obtain ⟨K, hK, hXK, hst⟩ := ((bas.gal.1 ⊥ _).2.2.2 hX bot_le).2.2.2
  have hcb : c ∈ DworkFamily.St.Gal ⊥ := by
    rw [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top c
  have hmv : RegularReciprocity.Moves c K K := ((bas.gal.1 ⊥ K).2.2.2 hK bot_le).2.2.1.mp hst c hcb
  have hNK : N ≤ K := le_sup_left.trans (le_sup_left.trans hXK)
  have hN1K : N1 ≤ K := le_sup_right.trans (le_sup_left.trans hXK)
  have hN2K : N2 ≤ K := le_sup_right.trans hXK
  have FF := (bas.frob K hK).1 P hP
  obtain ⟨g, hg⟩ := FF.2.2.2.1
  have hmF := FF.2.2.2.2.2.1 c K hmv
  have hg' : IsFrob K (c • P) (c * g * c) := by have := hmF.2.2.2.1 g hg; rwa [hi] at this
  have heps : eps p g = (DworkFamily.St.qN K P : Ql p) := (FF.2.2.2.2.2.2 p hpP).1 g hg
  refine ⟨c, hc, g, ((bas.gal.1 N K).1.mpr hNK) hg.1, (DworkFamily.St.qN K P : ℝ), ?_, ?_, ?_, ?_⟩
  · rw [FF.2.1]; push_cast
    exact one_lt_pow₀ (by exact_mod_cast FF.1) FF.2.2.1.ne'
  · rw [heps, map_natCast, Complex.norm_natCast]
  · exact h1 K hK hN1K g hg
  · rw [h2 K hK hN2K _ hg']
    show ((DworkFamily.St.qN K (c • P) : ℕ) : ℝ)⁻¹ = _
    rw [hmF.2.1]

end ConjugateGoodPlaces
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterDeRham

theorem psiEps_of (bas : RegularReciprocity.Basic) (hod : RegularReciprocity.Hodge) (brg : DeRhamReciprocity.F.BrG) (_ : EllipticTateModule.T.TateModuleExistence) : PsiEps := by
  intro p _ M _ U W e ρ v χ L hdR
  obtain ⟨μ, h⟩ := hdR
  exact CharacterComplexConjugation.core bas hod brg M L.fd μ χ h

theorem goodEl_of (bas : RegularReciprocity.Basic) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (enz : CurveWithPrescribedPoles.ENz) : ExistsElementWeightHalf := by
  intro epur p _ M _ U W e ρ v χ L ι N hN hMN
  exact ConjugateGoodPlaces.good_core bas existenceProperty enz epur M U W e ρ v χ L ι N hN hMN

end LineCharacterDeRham
end DeRhamReciprocity.N

end
end
