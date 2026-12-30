import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AdjointUnipotent
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace StrongIrreducibilityReduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def EllipticCohomologyIrreducible : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → CurveWithPrescribedPoles.IsCurveWithJPolesAt p M U W →
  EllipticTateModule.Tate M W e ρ → Irr (Gal M) (gen (EllipticTateModule.du ρ))

def ExistsNontrivialUnipotentElement : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → CurveWithPrescribedPoles.IsCurveWithJPolesAt p M U W →
  EllipticTateModule.Tate M W e ρ → ∀ K' : Fld, M ≤ K' → FiniteDimensional ℚ K' →
    ∃ u ∈ Gal K', (gen (EllipticTateModule.du ρ) u).val ≠ 1 ∧ ((gen (EllipticTateModule.du ρ) u).val - 1) ^ 2 = 0

def Nrm : Prop := ∀ (M K' : Fld), M ≤ K' → FiniteDimensional ℚ K' →
  ∃ K'' : Fld, K' ≤ K'' ∧ FiniteDimensional ℚ K'' ∧ GalOver M K''

end StrongIrreducibilityReduction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace StrongIrreducibilityAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open EigenvectorDecomposition TateModuleNonzeroMonodromy EllipticBigImage

theorem eUni_of (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EllipticBigImage.EzI) : StrongIrreducibilityReduction.ExistsNontrivialUnipotentElement := by
  intro p _ M _ U W e ρ hM hU hne hW hρ K' hK' hfd
  obtain ⟨P, hPU⟩ := hne
  obtain ⟨hP, hp⟩ := hU.max P hPU
  exact uni mZ eI hW.ovr hρ hP hp (fun t => ((hW.mul P hP hp).2 hPU) t) K' hK' hfd

theorem nrm_holds : StrongIrreducibilityReduction.Nrm := by
  intro M K' hK' hfd
  obtain ⟨Y, hY, hXY, hn⟩ := DeRhamReciprocity.FieldAndWeightBounds.closure_ex K' hfd
  exact ⟨Y, hXY, hY, hn.over (le_trans hK' hXY)⟩

theorem one_of {p : ℕ} [Fact p.Prime] {M : Fld} {r : Rep 2 (Ql p)} (hom : IsHom (Gal M) r) : r 1 = 1 := by
  have e := hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem eIrr_of (tX : EllipticTateModule.T.TateModuleExistence) (hN : StrongIrreducibilityReduction.Nrm) (hU : StrongIrreducibilityReduction.ExistsNontrivialUnipotentElement) (hI : StrongIrreducibilityReduction.EllipticCohomologyIrreducible) :
    AdjointUnipotentIrreducibility.EllipticStronglyIrreducible := by
  intro p _ M _ U W e ρ hM hU' hne hW hρ K' hK' hfd
  obtain ⟨-, hrep, -, -⟩ := ((tX M W hW.ovr).2.2.2.2 p).2 e ρ hρ
  have hom : IsHom (Gal M) (gen (EllipticTateModule.du ρ)) := gen_hom hrep.1 le_rfl
  have hIM := hI p M U W e ρ hM hU' hne hW hρ
  set r := gen (EllipticTateModule.du ρ) with hr
  intro V hV
  by_contra hc
  rw [not_or] at hc
  obtain ⟨K'', h1, h2, hgal⟩ := hN M K' hK' hfd
  obtain ⟨u, hu, hu1, hu2⟩ := hU p M U W e ρ hM hU' hne hW hρ K'' (le_trans hK' h1) h2
  obtain ⟨-, Q, -, -, hQ⟩ := uniq ((r u).val - 1) (sub_ne_zero.2 hu1) (by rw [← sq]; exact hu2)
  have hsub : Gal K'' ≤ Gal K' := gal_anti h1
  have hsubM : Gal K'' ≤ Gal M := gal_anti (le_trans hK' h1)
  have hVc := hQ V hc.1 hc.2 (fun v hv => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact V.sub_mem (hV u (hsub hu) v hv) hv)
  refine (not_or.2 hc) (hIM V ?_)
  intro g hg v hv
  have rinv : r g⁻¹ = (r g)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hom _ (inv_mem hg) _ hg, inv_mul_cancel, one_of hom])
  have ginv : ∀ w, (r g)⁻¹.val *ᵥ ((r g).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  let Vg : Submodule (Ql p) (Fin 2 → Ql p) := V.comap (Matrix.mulVecLin (r g)⁻¹.val)
  have mem : ∀ w, w ∈ Vg ↔ (r g)⁻¹.val *ᵥ w ∈ V := fun w => Iff.rfl
  have hb : Vg ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff V).1 hc.1
    intro h
    have hm : (r g).val *ᵥ y ∈ Vg := by rw [mem, ginv]; exact hy
    rw [h, Submodule.mem_bot] at hm
    apply hy0; rw [← ginv y, hm, Matrix.mulVec_zero]
  have ht : Vg ≠ ⊤ := by
    intro h; apply hc.2; rw [eq_top_iff]; intro y _
    have hm : (r g).val *ᵥ y ∈ Vg := h ▸ Submodule.mem_top
    rwa [mem, ginv] at hm
  have hs : ∀ w ∈ Vg, ((r u).val - 1) *ᵥ w ∈ Vg := by
    intro w hw; rw [mem] at hw ⊢
    have hc' : g⁻¹ * u * g ∈ Gal K'' := by
      have := hgal.2 g⁻¹ (inv_mem hg) u hu; rwa [inv_inv] at this
    have e : (r g)⁻¹.val * ((r u).val - 1) = ((r (g⁻¹ * u * g)).val - 1) * (r g)⁻¹.val := by
      rw [hom _ (mul_mem (inv_mem hg) (hsubM hu)) _ hg, hom _ (inv_mem hg) _ (hsubM hu), rinv]
      simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
        Units.mul_inv]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact V.sub_mem (hV _ (hsub hc') _ hw) hw
  have hVg := hQ Vg hb ht hs
  have hm : (r g).val *ᵥ v ∈ Vg := by rw [mem, ginv]; exact hv
  rwa [hVg, ← hVc] at hm

end StrongIrreducibilityAssembly

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace IrreducibilityOverBaseField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham

theorem sq_rel {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (x y z : Ql p) (a : ℤ) (h : x * y = z ^ a) :
    ‖ι x‖ ^ 2 * ‖ι y‖ ^ 2 = (‖ι z‖ ^ 2) ^ a := by
  rw [← mul_pow, ← norm_mul, ← map_mul, h, map_zpow₀, norm_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, mul_comm]

theorem noCyclotomicPowerLocal_of_exists_elements (io : ∀ (p : ℕ) [Fact p.Prime], Nonempty (Ql p ≃+* ℂ)) (hG : ExistsElementWeightHalf) (hU : UEl) : NoCyclotomicPowerLocal := by
  intro hP p _ M _ U W e ρ v χ hL a N hN hMN hrel
  obtain ⟨ι⟩ := io p
  obtain ⟨c, hc, g, hg, Q, hQ, he, h1, h2⟩ := hG hP p M U W e ρ v χ hL ι N hN hMN
  have r1 := sq_rel ι _ _ _ a (hrel c hc g hg)
  rw [h1, h2, he] at r1
  have hQ0 : 0 < Q := by linarith
  have ha : a = -1 := by
    have e1 : (Q ^ 2) ^ a = (Q ^ 2) ^ (-1 : ℤ) := by
      rw [← r1, zpow_neg_one, sq, mul_inv]
    exact zpow_right_injective₀ (by positivity) (by nlinarith) e1
  obtain ⟨c', hc', g', hg', Q', hQ', he', h1', h2'⟩ := hU hP p M U W e ρ v χ hL ι N hN hMN
  have r2 := sq_rel ι _ _ _ a (hrel c' hc' g' hg')
  rw [h1', he', ha, one_mul, zpow_neg_one] at r2
  have hQ1 : 1 < Q' ^ 2 := by nlinarith
  rcases h2' with h | h
  · rw [h] at r2
    have : (Q' ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ1
    linarith
  · rw [h] at r2
    have e2 : Q' = Q' ^ 2 := by
      have hq : Q' ≠ 0 := by positivity
      have := congrArg (·⁻¹) r2; simpa using this
    nlinarith

theorem ellipticCohomologyIrreducible_of_line_character (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EllipticBigImage.EzI) (hA : LineCharacterIsDeRham) (hB : PsiEps) (hC : NoCyclotomicPowerLocal)
    (hP : CurveWithPrescribedPoles.EllipticPurityWeightOne) : StrongIrreducibilityReduction.EllipticCohomologyIrreducible := by
  intro p _ M _ U W e ρ hM hU hne hW hρ V hV
  by_contra hc
  rw [not_or] at hc
  obtain ⟨u, hu, hu1, hu2⟩ := StrongIrreducibilityAssembly.eUni_of mZ eI p M U W e ρ hM hU hne hW hρ M le_rfl
    (DeRhamReciprocity.FieldAndWeightBounds.fd_of hM)
  obtain ⟨P, Q, hPQ, hQP, hQ⟩ := EigenvectorDecomposition.uniq ((gen (EllipticTateModule.du ρ) u).val - 1) (sub_ne_zero.2 hu1) (by rw [← sq]; exact hu2)
  have hVc := hQ V hc.1 hc.2 (fun w hw => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact V.sub_mem (hV u hu w hw) hw)
  set v : Fin 2 → Ql p := P *ᵥ ![1, 0] with hv
  have hQv : Q *ᵥ v = ![1, 0] := by rw [hv, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have vmem : v ∈ V := (hVc v).2 (by rw [hQv]; simp)
  have hline : ∀ w ∈ V, w = (Q *ᵥ w) 0 • v := by
    intro w hw
    have h1 := (hVc w).1 hw
    calc w = P *ᵥ (Q *ᵥ w) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      _ = P *ᵥ ((Q *ᵥ w) 0 • ![1, 0]) := by
        congr 1; ext i; fin_cases i <;> simp [h1]
      _ = _ := by rw [Matrix.mulVec_smul]
  have vnz : v ≠ 0 := by
    intro h; have h' := congrFun hQv 0; rw [h, Matrix.mulVec_zero] at h'; simp at h'
  let χ : G → (Ql p)ˣ := fun g =>
    if h : (Q *ᵥ ((gen (EllipticTateModule.du ρ) g).val *ᵥ v)) 0 = 0 then 1 else Units.mk0 _ h
  have heig : ∀ g ∈ Gal M, (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (χ g : Ql p) • v := by
    intro g hg
    have hm := hV g hg v vmem
    have h0 : (Q *ᵥ ((gen (EllipticTateModule.du ρ) g).val *ᵥ v)) 0 ≠ 0 := by
      intro h
      have h' := hline _ hm
      rw [h, zero_smul] at h'
      apply vnz
      have h'' := congrArg ((gen (EllipticTateModule.du ρ) g)⁻¹.val *ᵥ ·) h'
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h''
      exact h''
    simp only [χ, dif_neg h0, Units.val_mk0]
    exact hline _ hm
  have hL : Line p M U W e ρ v χ := ⟨hM, hU, hne, hW, hρ, vnz, heig⟩
  obtain ⟨a, N, hN, hMN, hrel⟩ := hB p M U W e ρ v χ hL (hA p M U W e ρ v χ hL)
  exact hC hP p M U W e ρ v χ hL a N hN hMN hrel

end IrreducibilityOverBaseField
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace InvariantLineCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham TateModuleNonzeroMonodromy EllipticBigImage

theorem span_ne_top {K : Type*} [Field K] (x : Fin 2 → K) : Submodule.span K {x} ≠ ⊤ := by
  intro h
  by_cases h0 : x 0 = 0
  · have hm : (![1, 0] : Fin 2 → K) ∈ Submodule.span K {x} := h ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hm
    have := congrFun ht 0
    simp [h0] at this
  · have hm : (![0, 1] : Fin 2 → K) ∈ Submodule.span K {x} := h ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hm
    have h1 := congrFun ht 0
    have h2 := congrFun ht 1
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1, zero_mul] at h2; exact zero_ne_one h2
    · exact h0 h1

variable {p : ℕ} [Fact p.Prime]

theorem tri_inv (A : GL (Fin 2) ℤ_[p]) (h10 : A.val 1 0 = 0) (h00 : A.val 0 0 ≠ 0) :
    (A⁻¹).val 1 0 = 0 ∧ (A⁻¹).val 1 1 * A.val 1 1 = 1 := by
  have e := congrArg Units.val (inv_mul_cancel A)
  rw [Units.val_mul, Units.val_one] at e
  have e0 := congrFun (congrFun e 1) 0
  have e1 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero] at e0 e1
  rw [Matrix.one_apply_ne (by decide)] at e0
  rw [Matrix.one_apply_eq] at e1
  rcases mul_eq_zero.1 e0 with e0 | e0
  · rw [e0, zero_mul, zero_add] at e1; exact ⟨e0, e1⟩
  · exact absurd e0 h00

theorem act_w (ρ : Rep 2 ℤ_[p]) (g : G) (X : GL (Fin 2) ℤ_[p]) (h10 : (X * ρ g * X⁻¹).val 1 0 = 0)
    (h00 : (X * ρ g * X⁻¹).val 0 0 ≠ 0) :
    (gen (EllipticTateModule.du ρ) g).val *ᵥ ((hQ p).mapMatrix X.valᵀ *ᵥ ![0, 1]) =
      (hQ p) (((X * ρ g * X⁻¹)⁻¹).val 1 1) • ((hQ p).mapMatrix X.valᵀ *ᵥ ![0, 1]) := by
  set A := X * ρ g * X⁻¹ with hA
  obtain ⟨b10, -⟩ := tri_inv A h10 h00
  have hr : ρ g = X⁻¹ * A * X := by rw [hA]; group
  have key : ((ρ g)⁻¹).valᵀ * X.valᵀ = X.valᵀ * (A⁻¹).valᵀ := by
    rw [hr, mul_inv_rev, mul_inv_rev, inv_inv, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    congr 1
    simp only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  have b10' : ((A : Matrix (Fin 2) (Fin 2) ℤ_[p])⁻¹) 1 0 = 0 := by simpa using b10
  rw [generic_dual_eq_inv_transpose, Matrix.mulVec_mulVec, ← map_mul, key, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply, b10, b10']

theorem span_stab {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) (a : K)
    (h : A *ᵥ x = a • x) : ∀ y ∈ Submodule.span K {x}, (A - 1) *ᵥ y ∈ Submodule.span K {x} := by
  intro y hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, h]
  exact Submodule.mem_span_singleton.2 ⟨t * (a - 1), by rw [mul_sub, sub_smul, mul_one, mul_smul]⟩

theorem w_ne (X : GL (Fin 2) ℤ_[p]) : (hQ p).mapMatrix X.valᵀ *ᵥ ![0, 1] ≠ 0 := by
  intro h
  have e : (hQ p).mapMatrix (X⁻¹).valᵀ * (hQ p).mapMatrix X.valᵀ = 1 := by
    rw [← map_mul, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one,
      map_one]
  have h2 := congrArg ((hQ p).mapMatrix (X⁻¹).valᵀ *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, e, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  have := congrFun h2 1
  simp at this

theorem d_sq (d : ℤˣ) : ((d : ℤ) : ℤ_[p]) * ((d : ℤ) : ℤ_[p]) = 1 := by
  rcases Int.units_eq_one_or d with hd | hd <;> simp [hd]

theorem chi_U (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) {M : Fld} [NumberField M] {U : Set (Ideal Zb)} {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ}
    (hL : Line p M U W e ρ v χ) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) :
    ∀ h ∈ loc M P, (χ h : Ql p) = 1 ∨ (χ h : Ql p) = -1 := by
  have ovr := hL.curveCondition.ovr
  haveI := cM_ell M W ovr
  have := ovr.fd
  obtain ⟨δ, -, ⟨N₀, f₀, hδ⟩, -, -, hl⟩ := mZ M (cM M W ovr) P hP (not_jInt_of_not_jIntP ovr hP hj)
  obtain ⟨⟨X, hX⟩, hK⟩ := hl p e ρ hp hL.tate
  obtain ⟨u, hu, hne⟩ := hK (M ⊔ N₀) le_sup_left inferInstance
  have hu' := Subgroup.mem_inf.1 hu
  have uM : u ∈ Gal M := gal_anti le_sup_left hu'.2
  have ul : u ∈ loc M P := Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P hu'.1, uM⟩
  have d1 : δ u = 1 := hδ u (Subgroup.mem_inf.2 ⟨ul, gal_anti le_sup_right hu'.2⟩)
  have e1 : EllipticTateModule.ez p u = 1 := eI p P hP hp u hu'.1
  have huni : ((gen (EllipticTateModule.du ρ) u).val - 1) ^ 2 = 0 := by
    obtain ⟨h10, h00, h11⟩ := hX u ul
    rw [d1] at h00 h11
    rw [e1] at h00
    exact uni_gen (conj_sq (X := X) (tri_sq h10 (by rw [h00]; simp) (by rw [h11]; simp)))
  obtain ⟨-, Q, -, -, hQu⟩ := EigenvectorDecomposition.uniq _ (sub_ne_zero.2 (gen_ne hne)) (by rw [← sq]; exact huni)
  set w := (hQ p).mapMatrix X.valᵀ *ᵥ ![0, 1] with hw
  have hact : ∀ g ∈ loc M P, (gen (EllipticTateModule.du ρ) g).val *ᵥ w = (hQ p) ((X * ρ g * X⁻¹).val 1 1) • w := by
    intro g hg
    obtain ⟨a10, a00, a11⟩ := hX g hg
    have h00' : (X * ρ g * X⁻¹).val 0 0 ≠ 0 := by
      rw [a00]
      exact mul_ne_zero (fun h => by have := d_sq (p := p) (δ g); rw [h, zero_mul] at this; exact zero_ne_one this)
        (Units.ne_zero _)
    rw [hw, act_w ρ g X a10 h00']
    congr 2
    obtain ⟨-, b11⟩ := tri_inv _ a10 h00'
    have s := d_sq (p := p) (δ g)
    rw [← a11] at s
    calc _ = (X * ρ g * X⁻¹)⁻¹.val 1 1 * ((X * ρ g * X⁻¹).val 1 1 * (X * ρ g * X⁻¹).val 1 1) := by rw [s, mul_one]
      _ = _ := by rw [← mul_assoc, b11, one_mul]
  have hvw : v ∈ Submodule.span (Ql p) {w} := by
    have sv := hQu (Submodule.span (Ql p) {v}) (Submodule.span_singleton_eq_bot.not.2 hL.nz) (span_ne_top v)
      (span_stab _ v _ (hL.eig u uM))
    have sw := hQu (Submodule.span (Ql p) {w}) (Submodule.span_singleton_eq_bot.not.2 (w_ne X)) (span_ne_top w)
      (span_stab _ w _ (hact u ul))
    exact (sw v).2 ((sv v).1 (Submodule.mem_span_singleton_self v))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hvw
  intro h hh
  have c1 := hL.eig h (Subgroup.mem_inf.1 hh).2
  have c2 : (gen (EllipticTateModule.du ρ) h).val *ᵥ v = (hQ p) ((X * ρ h * X⁻¹).val 1 1) • v := by
    rw [← hs, Matrix.mulVec_smul, hact h hh, smul_comm]
  have c3 : (χ h : Ql p) = (hQ p) ((X * ρ h * X⁻¹).val 1 1) := smul_left_injective _ hL.nz (c1.symm.trans c2)
  obtain ⟨-, -, a11⟩ := hX h hh
  rw [c3, a11]
  rcases Int.units_eq_one_or (δ h) with hd | hd <;> simp [hd]

end InvariantLineCharacter
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham

structure CrystallineCaseHypotheses : Prop where
  coh : UnitarySimilitudeShimura.HasCoh
  cheb : CharactersWithLocalConditions.Chebotarev
  firstCondition₂ : EllipticTateModule.T.WeierstrassProjectiveModel
  pm : EllipticTateModule.T.PointMapAdditive
  existenceProperty : EllipticTateModule.T.TateModuleExistence
  goodReductionBasics₂ : EllipticTateModule.T.GoodReductionBasics
  tateModuleGoodReduction₂ : EllipticTateModule.T.TateModuleGoodReduction
  determinantCondition : EllipticTateModule.T.TateDeterminantCyclotomic
  n2 : EllipticTateModule.T.N2

def LineCharacterHasIntegralModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∃ r : Rep 1 (Ol p), IsRep (Gal M) r ∧ ∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g

def LineCharacterCrystalline₂ : Prop := CrystallineCaseHypotheses → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → (∃ g ∈ Gal M, (χ g : Ql p) ≠ 1) →
  (∃ g ∈ Gal M, (χ g : Ql p) ≠ (gen (EllipticTateModule.du ρ) g).val.det) →
  ∀ r : Rep 1 (Ol p), IsRep (Gal M) r → (∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → UnitarySimilitudeShimura.CrisBox 1 M P r

def DeRhamCharacterOfCrystalline : Prop := EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.GoodReductionBasics → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
  (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), Line p M U W e ρ v χ →
  ∀ r : Rep 1 (Ol p), IsRep (Gal M) r → (∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → UnitarySimilitudeShimura.CrisBox 1 M P r) → ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

def TrivialAndDetCharacterDeRham : Prop := RegularReciprocity.Hodge → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateDeterminantCyclotomic → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
  (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), Line p M U W e ρ v χ →
  ((∀ g ∈ Gal M, (χ g : Ql p) = 1) ∨ ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det) →
  ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

theorem crysCh_of (hI : LineCharacterHasIntegralModel) (hC : LineCharacterCrystalline₂) (hG : DeRhamCharacterOfCrystalline) (hE : TrivialAndDetCharacterDeRham) (hH : RegularReciprocity.Hodge) (h : CrystallineCaseHypotheses) : LineCharacterIsDeRham := by
  intro p _ M _ U W e ρ v χ hl
  by_cases h1 : ∀ g ∈ Gal M, (χ g : Ql p) = 1
  · exact hE hH h.existenceProperty h.determinantCondition p M U W e ρ v χ hl (Or.inl h1)
  by_cases h2 : ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det
  · exact hE hH h.existenceProperty h.determinantCondition p M U W e ρ v χ hl (Or.inr h2)
  push Not at h1 h2
  obtain ⟨r, hr, er⟩ := hI p M U W e ρ v χ hl
  exact hG h.existenceProperty h.tateModuleGoodReduction₂ h.goodReductionBasics₂ p M U W e ρ v χ hl r hr er (hC h p M U W e ρ v χ hl h1 h2 r hr er)

end LineCharacterProperties
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace IntegralLineCharacter

def ConditionalIntegralLineCharacter : Prop := EllipticTateModule.T.TateModuleExistence → LineCharacterProperties.LineCharacterHasIntegralModel

end IntegralLineCharacter
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterProperties
namespace EigenvalueNormBound
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham

variable {p : ℕ} [Fact p.Prime]

theorem norm_coe_integer_le_one₅ (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := by
  have h : ‖(x : Ql p)‖₊ ≤ 1 := x.2
  exact_mod_cast h

theorem norm_eig {B : Matrix (Fin 2) (Fin 2) (Ql p)} (hB : ∀ i j, ‖B i j‖ ≤ 1) {v : Fin 2 → Ql p} (hv : v ≠ 0)
    {c : Ql p} (h : B *ᵥ v = c • v) : ‖c‖ ≤ 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) Finset.univ_nonempty
  have hvi : v i ≠ 0 := by
    intro h0; apply hv; funext k
    have := hi k (Finset.mem_univ _); rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have e : (B *ᵥ v) i = c * v i := by rw [h]; rfl
  have b : ‖(B *ᵥ v) i‖ ≤ ‖v i‖ := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
      exact (mul_le_mul (hB _ _) (hi _ (Finset.mem_univ _)) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [e, norm_mul] at b
  have hp : 0 < ‖v i‖ := norm_pos_iff.2 hvi
  nlinarith

end EigenvalueNormBound
end LineCharacterProperties
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterProperties
namespace EigenvalueUnit
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham EigenvalueNormBound

variable {p : ℕ} [Fact p.Prime]

theorem mem_integer_of_norm_le_one {x : Ql p} (h : ‖x‖ ≤ 1) : x ∈ Ol p := by
  show ‖x‖₊ ≤ 1
  exact_mod_cast h

def unitOf (χ : G → (Ql p)ˣ) (g : G) : (Ol p)ˣ :=
  if h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1 then
    ⟨⟨χ g, mem_integer_of_norm_le_one h.1⟩, ⟨_, mem_integer_of_norm_le_one h.2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩ else 1

def intModel (χ : G → (Ql p)ˣ) : Rep 1 (Ol p) := fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (unitOf χ g)

theorem coe_unitOf₂ {χ : G → (Ql p)ˣ} {g : G} (h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1) :
    ((unitOf χ g : Ol p) : Ql p) = χ g := by
  rw [unitOf, dif_pos h]

theorem generic_intModel_eq {χ : G → (Ql p)ˣ} {g : G} (h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1) :
    gen (intModel χ) g = RegularReciprocity.chRep χ g := by
  ext i j
  simp [gen, intModel, RegularReciprocity.chRep, Matrix.GeneralLinearGroup.map, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact coe_unitOf₂ h
  · simp

theorem gen_ent (D : Rep 2 (Ol p)) (g : G) (i j : Fin 2) : (gen D g).val i j = ((D g).val i j : Ql p) := rfl

theorem gen_inv_ent (D : Rep 2 (Ol p)) (g : G) (i j : Fin 2) :
    ((gen D g)⁻¹).val i j = (((D g)⁻¹).val i j : Ql p) := by
  rw [gen, ← map_inv]; rfl

theorem eig_inv {A : GL (Fin 2) (Ql p)} {v : Fin 2 → Ql p} {c : (Ql p)ˣ} (h : A.val *ᵥ v = (c : Ql p) • v) :
    (A⁻¹).val *ᵥ v = (((c⁻¹ : (Ql p)ˣ)) : Ql p) • v := by
  have e : (A⁻¹).val *ᵥ (A.val *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  conv_lhs => rw [← one_smul (Ql p) ((A⁻¹).val *ᵥ v), ← Units.inv_mul c, ← smul_smul, e]

theorem eig_eq {A : Matrix (Fin 2) (Fin 2) (Ql p)} {v : Fin 2 → Ql p} (hv : v ≠ 0) {c c' : Ql p}
    (h : A *ᵥ v = c • v) (h' : A *ᵥ v = c' • v) : c = c' :=
  smul_left_injective (Ql p) hv (h.symm.trans h')

end EigenvalueUnit
end LineCharacterProperties
end DeRhamReciprocity.N
end
end
