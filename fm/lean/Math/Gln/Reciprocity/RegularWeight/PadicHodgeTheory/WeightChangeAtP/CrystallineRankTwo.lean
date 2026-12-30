import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.FrobeniusPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.CyclotomicTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.BlockDiagonal
section

open scoped Matrix Classical
open PadicHodge Polynomial SemistableCompatibility.WeilGroupFrobeniusDegree

noncomputable section

namespace SemistableCompatibility
namespace CrystallineStableLinePurity
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def lineCoordinate₃ (v : Fin n → Qp p) (hv : v ≠ 0) : Submodule.span (Qp p) {v} →ₗ[Qp p] (Fin 1 → Qp p) :=
  (LinearEquiv.funUnique (Fin 1) (Qp p) (Qp p)).symm.toLinearMap ∘ₗ
    (LinearEquiv.toSpanNonzeroSingleton (Qp p) _ v hv).symm.toLinearMap

theorem lineCoordinate_smul (v : Fin n → Qp p) (hv : v ≠ 0) (a : Qp p) (h : a • v ∈ Submodule.span (Qp p) {v}) :
    lineCoordinate₃ v hv ⟨a • v, h⟩ = fun _ => a := by
  have e : (LinearEquiv.toSpanNonzeroSingleton (Qp p) _ v hv).symm ⟨a • v, h⟩ = a := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  funext i
  simp [lineCoordinate₃, e]

theorem lineCoordinate_surjective (v : Fin n → Qp p) (hv : v ≠ 0) : Function.Surjective (lineCoordinate₃ v hv) :=
  (LinearEquiv.funUnique (Fin 1) (Qp p) (Qp p)).symm.surjective.comp
    (LinearEquiv.toSpanNonzeroSingleton (Qp p) _ v hv).symm.surjective

theorem kil_of_crystalline_stable_line {H : Subgroup (Γ p)} {ρ : LRep p n} {v : Fin n → Qp p} (hv : v ≠ 0) {χ : Γ p → Qp p}
    (hχ : ∀ g ∈ H, (ρ g).val *ᵥ v = χ g • v) {τ : LRep p 1}
    (hτ : ∀ g ∈ H, (τ g).val = algebraMap (Qp p) _ (χ g)) {f : ℕ} (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hc : Crys H ρ)
    {Q : (Qp p)[X]} (hk : EichlerShimuraIwahori.PolynomialKillsDcris H ρ f Q) : EichlerShimuraIwahori.PolynomialKillsDcris H τ f Q := by
  have L := EichlerShimuraIwahori.laws_holds p
  have h1 := (L.scal n H ρ f _ Q.coeff).1 hk
  refine (L.scal 1 H τ f _ Q.coeff).2 (EichlerShimuraIwahori.subQ_holds p n 1 H ρ τ f _ _ _ (Submodule.span (Qp p) {v}) (lineCoordinate₃ v hv) hRD
    (lineCoordinate_surjective v hv) ?_ ?_ hc h1)
  · rintro g hg ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have e : (ρ g).val *ᵥ (a • v) = (a * χ g) • v := by
      rw [Matrix.mulVec_smul, hχ g hg, smul_smul]
    refine ⟨e ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_⟩
    simp only [e, lineCoordinate_smul, hτ g hg]
    funext i
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, mul_comm]
  · rintro e - ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have e1 : Matrix.scalar (Fin n) (Q.coeff e) *ᵥ (a • v) = (Q.coeff e * a) • v := by
      funext i; rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]; simp [mul_assoc]
    refine ⟨e1 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_⟩
    simp only [e1, lineCoordinate_smul]
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end CrystallineStableLinePurity
end SemistableCompatibility

namespace SemistableCompatibility
namespace CrystallineStableLinePurity
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def eigenvalueAtCoord (ρ : LRep p n) (v : Fin n → Qp p) (i₀ : Fin n) (g : Γ p) : Qp p := ((ρ g).val *ᵥ v) i₀ / v i₀

def eigenvalueCharUnit (ρ : LRep p n) (v : Fin n → Qp p) (i₀ : Fin n) (g : Γ p) : (Qp p)ˣ :=
  if h : eigenvalueAtCoord ρ v i₀ g = 0 then 1 else Units.mk0 _ h

def eigenvalueCharRep (ρ : LRep p n) (v : Fin n → Qp p) (i₀ : Fin n) : LRep p 1 := fun g =>
  Units.map (algebraMap (Qp p) (Matrix (Fin 1) (Fin 1) (Qp p))).toMonoidHom (eigenvalueCharUnit ρ v i₀ g)

variable {H : Subgroup (Γ p)} {ρ : LRep p n} {v : Fin n → Qp p} {i₀ : Fin n}

theorem chi_eq (hi : v i₀ ≠ 0) {g : Γ p} {c : Qp p} (h : (ρ g).val *ᵥ v = c • v) : eigenvalueAtCoord ρ v i₀ g = c := by
  rw [eigenvalueAtCoord, h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi, mul_one]

theorem chi_spec (hi : v i₀ ≠ 0) {g : Γ p} (h : ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) :
    (ρ g).val *ᵥ v = eigenvalueAtCoord ρ v i₀ g • v := by
  obtain ⟨c, hc⟩ := h; rw [chi_eq hi hc, hc]

theorem chi_ne (hi : v i₀ ≠ 0) {g : Γ p} (h : ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) : eigenvalueAtCoord ρ v i₀ g ≠ 0 := by
  intro h0
  have e := chi_spec hi h
  rw [h0, zero_smul] at e
  have e2 := congrArg (fun x => (ρ g)⁻¹.val *ᵥ x) e
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at e2
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at e2
  exact hi (by rw [e2]; rfl)

theorem eigenvalueCharRep_val {g : Γ p} (h : eigenvalueAtCoord ρ v i₀ g ≠ 0) :
    (eigenvalueCharRep ρ v i₀ g).val = algebraMap (Qp p) _ (eigenvalueAtCoord ρ v i₀ g) := by
  simp [eigenvalueCharRep, eigenvalueCharUnit, h]

theorem chi_mul (hr : IsRepL H ρ) (hi : v i₀ ≠ 0) (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) {a b : Γ p}
    (ha : a ∈ H) (hb : b ∈ H) : eigenvalueAtCoord ρ v i₀ (a * b) = eigenvalueAtCoord ρ v i₀ a * eigenvalueAtCoord ρ v i₀ b := by
  apply chi_eq hi
  rw [hr.2.1 a ha b hb, Units.val_mul, ← Matrix.mulVec_mulVec, chi_spec hi (hl b hb), Matrix.mulVec_smul,
    chi_spec hi (hl a ha), smul_smul, mul_comm]

theorem chi_cont (hr : IsRepL H ρ) : ContinuousOn (eigenvalueAtCoord ρ v i₀) H := by
  have h1 : Continuous fun M : Matrix (Fin n) (Fin n) (Qp p) => (M *ᵥ v) i₀ :=
    (continuous_apply i₀).comp (continuous_id.matrix_mulVec continuous_const)
  exact (h1.comp_continuousOn hr.2.2).div_const _

theorem isRepL_eigenvalueCharRep (hr : IsRepL H ρ) (hi : v i₀ ≠ 0) (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) :
    IsRepL H (eigenvalueCharRep ρ v i₀) := by
  refine ⟨hr.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, eigenvalueCharRep_val (chi_ne hi (hl _ (H.mul_mem ha hb))), eigenvalueCharRep_val (chi_ne hi (hl a ha)),
      eigenvalueCharRep_val (chi_ne hi (hl b hb)), chi_mul hr hi hl ha hb, map_mul]
  · have hc : ContinuousOn (fun g => algebraMap (Qp p) (Matrix (Fin 1) (Fin 1) (Qp p)) (eigenvalueAtCoord ρ v i₀ g)) H := by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      have e : ∀ g, algebraMap (Qp p) (Matrix (Fin 1) (Fin 1) (Qp p)) (eigenvalueAtCoord ρ v i₀ g) i j = eigenvalueAtCoord ρ v i₀ g := by
        intro g; rw [Subsingleton.elim i j]; simp [Matrix.algebraMap_eq_diagonal]
      simp only [e]; exact chi_cont hr
    exact hc.congr fun g hg => eigenvalueCharRep_val (chi_ne hi (hl g hg))

end CrystallineStableLinePurity
end SemistableCompatibility

namespace SemistableCompatibility
namespace CrystallineStableLinePurity
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {v : Fin n → Qp p} {i₀ : Fin n}

theorem chi_one (hr : IsRepL H ρ) (hi : v i₀ ≠ 0) (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) :
    eigenvalueAtCoord ρ v i₀ 1 = 1 := by
  have e := chi_mul hr hi hl H.one_mem H.one_mem
  rw [one_mul] at e
  have h0 := chi_ne hi (hl 1 H.one_mem)
  exact (mul_eq_left₀ h0).1 e.symm

theorem chi_pow (hr : IsRepL H ρ) (hi : v i₀ ≠ 0) (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) {g : Γ p}
    (hg : g ∈ H) (k : ℕ) : eigenvalueAtCoord ρ v i₀ (g ^ k) = eigenvalueAtCoord ρ v i₀ g ^ k := by
  induction k with
  | zero => simpa using chi_one hr hi hl
  | succ k ih => rw [pow_succ, chi_mul hr hi hl (H.pow_mem hg k) hg, ih, pow_succ]

theorem chi_norm (ι : Qp p ≃+* ℂ) (hr : IsRepL H ρ) (hi : v i₀ ≠ 0)
    (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) (hun : ∀ g ∈ H, Deg g 0 0 → eigenvalueAtCoord ρ v i₀ g = 1)
    {g₀ : Γ p} (hg₀ : g₀ ∈ H) {f₀ : ℕ} (hf₀ : 0 < f₀) (hd₀ : Deg g₀ 0 f₀)
    (h₀ : ‖ι (eigenvalueAtCoord ρ v i₀ g₀)‖ ^ 2 = (p : ℝ) ^ f₀) {g : Γ p} (hg : g ∈ H) {f : ℕ} (hd : Deg g 0 f) :
    ‖ι (eigenvalueAtCoord ρ v i₀ g)‖ ^ 2 = (p : ℝ) ^ f := by
  have d1 := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd f₀
  have d2 := deg_inv (PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₀ f)
  have d3 : Deg (g ^ f₀ * (g₀ ^ f)⁻¹) 0 0 :=
    PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel (f * f₀) (by simpa [mul_comm] using deg_mul d1 d2)
  have hh : g ^ f₀ * (g₀ ^ f)⁻¹ ∈ H := H.mul_mem (H.pow_mem hg _) (H.inv_mem (H.pow_mem hg₀ _))
  have eg : g ^ f₀ = g ^ f₀ * (g₀ ^ f)⁻¹ * g₀ ^ f := by group
  have e : eigenvalueAtCoord ρ v i₀ g ^ f₀ = eigenvalueAtCoord ρ v i₀ g₀ ^ f := by
    rw [← chi_pow hr hi hl hg, ← chi_pow hr hi hl hg₀, eg, chi_mul hr hi hl hh (H.pow_mem hg₀ _), hun _ hh d3,
      one_mul]
  have e3 : (‖ι (eigenvalueAtCoord ρ v i₀ g)‖ ^ 2) ^ f₀ = ((p : ℝ) ^ f) ^ f₀ := by
    calc (‖ι (eigenvalueAtCoord ρ v i₀ g)‖ ^ 2) ^ f₀ = (‖ι (eigenvalueAtCoord ρ v i₀ g)‖ ^ f₀) ^ 2 := by ring
    _ = (‖ι (eigenvalueAtCoord ρ v i₀ g₀)‖ ^ f) ^ 2 := by rw [← norm_pow, ← map_pow, e, map_pow, norm_pow]
    _ = (‖ι (eigenvalueAtCoord ρ v i₀ g₀)‖ ^ 2) ^ f := by ring
    _ = ((p : ℝ) ^ f₀) ^ f := by rw [h₀]
    _ = ((p : ℝ) ^ f) ^ f₀ := by ring
  exact (pow_left_inj₀ (by positivity) (by positivity) hf₀.ne').1 e3

end CrystallineStableLinePurity
end SemistableCompatibility

namespace SemistableCompatibility
namespace CrystallineStableLinePurity
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {ρ : LRep p 2} {v : Fin 2 → Qp p} {i₀ : Fin 2}

theorem root_two {A : Matrix (Fin 2) (Fin 2) (Qp p)} {χ α : Qp p} (hχ : A.charpoly.eval χ = 0)
    (hα : A.charpoly.IsRoot α) : α = χ ∨ α * χ = A.det := by
  rw [Matrix.charpoly_fin_two] at hχ hα
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hχ hα
  have e : (α - χ) * (α * χ - A.det) = 0 := by linear_combination (-α) * hχ + χ * hα
  rcases mul_eq_zero.1 e with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem pure_line (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) (ho : IsOpen (H : Set (Γ p)))
    (hc : Crys H ρ) (hdet : ∀ g ∈ H, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) (hi : v i₀ ≠ 0)
    (hl : ∀ g ∈ H, ∃ c : Qp p, (ρ g).val *ᵥ v = c • v) (hun : ∀ g ∈ H, Deg g 0 0 → eigenvalueAtCoord ρ v i₀ g = 1)
    (hfr : ∀ g ∈ H, ∀ f : ℕ, 0 < f → Deg g 0 f → ‖ι (eigenvalueAtCoord ρ v i₀ g)‖ ^ 2 = (p : ℝ) ^ f) :
    SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι 1 H ρ := by
  have hs := hN.cris 2 H ρ hc
  obtain ⟨r, J, hWD⟩ := hW.ex 2 H H ρ hc.1 le_rfl hs
  have h0 := ((PadicHodge.weilDeligne_laws (p := p)).cris 2 H ρ r _ hWD).1.1 ⟨H, le_rfl, hc⟩
  rw [h0] at hWD
  refine ⟨r, hWD, fun g hg f hf hd α hα => ?_⟩
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := ⟨hf, fun x hx hx1 => by
    have := hd x hx1
    rwa [hx g hg, pow_zero, pow_one] at this⟩
  have L := EichlerShimuraIwahori.laws_holds p
  have hFm := L.wd 2 H ρ f r 0 g hRD hc hWD hg hd
  have hK := (L.iff 2 H ρ f _ _ ho hRD hFm).2 (Matrix.aeval_self_charpoly _)
  have hv : v ≠ 0 := fun h => hi (by rw [h]; rfl)
  have hK1 := CrystallineStableLinePurity.kil_of_crystalline_stable_line hv (fun g hg => chi_spec hi (hl g hg)) (τ := eigenvalueCharRep ρ v i₀)
    (fun g hg => eigenvalueCharRep_val (chi_ne hi (hl g hg))) hRD hc hK
  have hunr : ∀ g ∈ H, Deg g 0 0 → eigenvalueCharRep ρ v i₀ g = 1 := fun g hg hd0 => Units.ext (by
    rw [eigenvalueCharRep_val (chi_ne hi (hl g hg)), hun g hg hd0, map_one, Units.val_one])
  have hFm1 := L.unr 1 H (eigenvalueCharRep ρ v i₀) f g hRD (isRepL_eigenvalueCharRep hc.1 hi hl) hunr hg hd
  have hroot := (L.iff 1 H _ f _ _ ho hRD hFm1).1 hK1
  rw [eigenvalueCharRep_val (chi_ne hi (hl g hg)), Polynomial.aeval_algebraMap_apply] at hroot
  have hroot' : (r g).charpoly.eval (eigenvalueAtCoord ρ v i₀ g) = 0 := by
    have := congrFun (congrFun hroot 0) 0
    simpa [Matrix.algebraMap_eq_diagonal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
  have hdn := RankTwoDualPurity.det_norm hW ι hWD hdet hg hd
  have hχ := hfr g hg f hf hd
  rw [zpow_one]
  rcases root_two hroot' hα with e | e
  · rw [e, hχ]
  · have e2 := congrArg (fun x => ‖ι x‖ ^ 2) e
    simp only [map_mul, norm_mul, mul_pow, hχ, hdn] at e2
    have hp : (0 : ℝ) < (p : ℝ) ^ f := by
      have := (Fact.out : p.Prime).pos; positivity
    nlinarith [e2]

end CrystallineStableLinePurity
end SemistableCompatibility

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section

namespace SemistableCompatibility
namespace OrdinaryLinePurity
variable {p : ℕ} [Fact p.Prime]

theorem line_Z (X A : GL (Fin 2) ℤ_[p]) (h10 : (X * A⁻¹ * X⁻¹).val 1 0 = 0) :
    (A⁻¹.val)ᵀ *ᵥ (fun i => X.val 1 i) = (X * A⁻¹ * X⁻¹).val 1 1 • (fun i => X.val 1 i) := by
  have hXA : X.val * A⁻¹.val = (X * A⁻¹ * X⁻¹).val * X.val := by
    simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, mul_one]
  have e : (fun i => X.val 1 i) ᵥ* A⁻¹.val = fun i => (X.val * A⁻¹.val) 1 i := by
    funext i; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  rw [Matrix.mulVec_transpose, e, hXA]
  generalize (X * A⁻¹ * X⁻¹).val = D at h10 ⊢
  funext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10]

theorem hQ_injective : Function.Injective (DeRhamReciprocity.N.EllipticBigImage.hQ p) := fun _ _ h =>
  DeRhamReciprocity.N.TateModuleNonzeroMonodromy.padicInt_embedding_injective p (Subtype.ext h)

theorem row_ne (X : GL (Fin 2) ℤ_[p]) : ∃ i₀ : Fin 2, DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i₀) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : ∀ i, X.val 1 i = 0 := fun i => hQ_injective (by rw [h i, map_zero])
  have hu := Matrix.isUnits_det_units X
  rw [Matrix.det_fin_two, h0 0, h0 1, mul_zero, mul_zero, sub_zero] at hu
  exact not_isUnit_zero hu


theorem line_loc (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (hX : EllipticTateModule.T.TateModuleExistence) {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[p]} (hov : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) {a : ℤ} (hga : EllipticTateModule.GoodAt M W P a) (hpa : ¬ (p : ℤ) ∣ a) (j : Qb →+* Ql p) :
    ∃ X : GL (Fin 2) ℤ_[p], (∀ g ∈ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g).val *ᵥ
        (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) = DeRhamReciprocity.N.EllipticBigImage.hQ p ((X * (ρ (PadicHodge.res j g))⁻¹ * X⁻¹).val 1 1) •
          (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i))) ∧
      (∀ g ∈ Ine P ⊓ Gal M, (X * (ρ g)⁻¹ * X⁻¹).val 1 1 = 1) ∧
      ∀ γ ∈ Gal M, IsFrob M P γ⁻¹ → (X * (ρ γ)⁻¹ * X⁻¹).val 1 1 ^ 2 - a * (X * (ρ γ)⁻¹ * X⁻¹).val 1 1 +
        (EllipticTateModule.normOfPlaceUnder M P : ℤ_[p]) = 0 := by
  obtain ⟨X, h1, h2, h3⟩ := hT p M W e ρ P a hov hρ hP hga hpP hpa
  have hom : IsHom (Gal M) ρ := (((hX M W hov).2.2.2.2 p).2 e ρ hρ).1
  have hinv : ∀ γ ∈ Gal M, (ρ γ)⁻¹ = ρ γ⁻¹ := fun γ hγ => (DeRhamReciprocity.N.DualTateModuleCharpoly.hom_inv hom hγ).symm
  refine ⟨X, fun g hg => ?_, fun g hg => ?_, fun γ hγ hf => ?_⟩
  · have hg' : PadicHodge.res j g ∈ loc M P := hg
    have h10 : (X * (ρ (PadicHodge.res j g))⁻¹ * X⁻¹).val 1 0 = 0 := by
      rw [hinv _ hg'.2]; exact h1 _ (inv_mem hg')
    have e := line_Z X (ρ (PadicHodge.res j g)) h10
    show (gen (EllipticTateModule.du ρ) (PadicHodge.res j g)).val *ᵥ _ = _
    rw [DeRhamReciprocity.N.EllipticBigImage.generic_dual_eq_inv_transpose]
    funext i
    have := congrArg (DeRhamReciprocity.N.EllipticBigImage.hQ p) (congrFun e i)
    rw [RingHom.map_mulVec] at this
    rw [RingHom.mapMatrix_apply]
    convert this using 1 <;> first | rfl | (change _ * _ = DeRhamReciprocity.N.EllipticBigImage.hQ p (_ * _); rw [map_mul])
  · rw [hinv g hg.2]; exact h2 _ (inv_mem hg)
  · rw [hinv γ hγ]; exact h3 _ hf

end OrdinaryLinePurity
end SemistableCompatibility

namespace SemistableCompatibility
namespace OrdinaryLinePurity
variable {p : ℕ} [Fact p.Prime]

theorem ord_pure (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (hX : EllipticTateModule.T.TateModuleExistence) (hG : EllipticTateModule.T.GoodReductionBasics)
    (ι : Ql p ≃+* ℂ) {M : Fld} [NumberField M] {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[p]} (hov : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) {a : ℤ} (hga : EllipticTateModule.GoodAt M W P a) (hpa : ¬ (p : ℤ) ∣ a) {j : Qb →+* Ql p}
    (hj : PadicHodge.Ind j P) (hc : PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)))
    (hdet : ∀ g ∈ PadicHodge.localGaloisComap j M P,
      (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g).val.det * ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1) :
    SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι 1 (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) := by
  obtain ⟨X, hl, hu, hfr⟩ := OrdinaryLinePurity.line_loc hT hX hov hρ hP hpP hga hpa j
  obtain ⟨i₀, hi⟩ := OrdinaryLinePurity.row_ne X
  have hl' : ∀ g ∈ PadicHodge.localGaloisComap j M P, ∃ c : PadicHodge.Qp p, (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g).val *ᵥ
      (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) = c • (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) :=
    fun g hg => ⟨_, hl g hg⟩
  have hchi : ∀ g ∈ PadicHodge.localGaloisComap j M P, CrystallineStableLinePurity.eigenvalueAtCoord (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) i₀ g =
      DeRhamReciprocity.N.EllipticBigImage.hQ p ((X * (ρ (PadicHodge.res j g))⁻¹ * X⁻¹).val 1 1) := fun g hg => CrystallineStableLinePurity.chi_eq hi (hl g hg)
  have hun : ∀ g ∈ PadicHodge.localGaloisComap j M P, PadicHodge.Deg g 0 0 →
      CrystallineStableLinePurity.eigenvalueAtCoord (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) i₀ g = 1 := fun g hg hd => by
    have hg' : PadicHodge.res j g ∈ loc M P := hg
    rw [hchi g hg, hu _ ⟨((PadicHodge.trans p).ine P j g hj).2 hd, hg'.2⟩, map_one]
  have hm : ((p : 𝓞 M)) ∈ P.comap (algebraMap (𝓞 M) Zb) := by
    rw [Ideal.mem_comap, map_natCast]; exact hpP
  let wv : IsDedekindDomain.HeightOneSpectrum (𝓞 M) :=
    ⟨P.comap (algebraMap (𝓞 M) Zb), Ideal.IsPrime.comap _, fun h => by
      rw [h, Ideal.mem_bot] at hm
      exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hm⟩
  let vv : UnitarySimilitudeShimura.Over M wv := ⟨P, hP, rfl⟩
  obtain ⟨⟨f₀, hq⟩, hR2⟩ := EichlerShimuraIwahori.rDw p M wv vv hpP
  obtain ⟨hRD, g₀, hg₀, hd₀, hfb⟩ := hR2 j hj f₀ hq
  have hqP : EllipticTateModule.normOfPlaceUnder M P = p ^ f₀ := hq
  have hg₀' : PadicHodge.res j g₀ ∈ loc M P := hg₀
  have hfr0 := hfr _ hg₀'.2 hfb
  have hβ : ‖ι (CrystallineStableLinePurity.eigenvalueAtCoord (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) (fun i => DeRhamReciprocity.N.EllipticBigImage.hQ p (X.val 1 i)) i₀ g₀)‖ ^ 2 =
      (p : ℝ) ^ f₀ := by
    rw [hchi g₀ hg₀]
    have h1 := congrArg (fun x => ι (DeRhamReciprocity.N.EllipticBigImage.hQ p x)) hfr0
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_zero] at h1
    generalize ι (DeRhamReciprocity.N.EllipticBigImage.hQ p ((X * (ρ (PadicHodge.res j g₀))⁻¹ * X⁻¹).val 1 1)) = z at h1 ⊢
    have hle : ((a : ℝ)) ^ 2 ≤ 4 * (EllipticTateModule.normOfPlaceUnder M P : ℝ) := by
      exact_mod_cast ((hG M W hov).2 P a hP hga).2.2.1
    have h2 := DeRhamReciprocity.N.EllipticFrobeniusPurity.weil a (EllipticTateModule.normOfPlaceUnder M P) hle z (by push_cast; linear_combination h1)
    rw [← Complex.normSq_eq_norm_sq, h2, hqP]
    push_cast; ring
  exact CrystallineStableLinePurity.pure_line hN hW ι hc.1.1 hc hdet hi hl' hun fun g hg f _ hd =>
    CrystallineStableLinePurity.chi_norm ι hc.1 hi hl' hun hg₀ hRD.1 hd₀ hβ hg hd

end OrdinaryLinePurity
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
namespace EllipticPurityManyPlaces

def EllipticPureOverPManyPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) →
  IsMultiplicativeOrdinaryCurve p M U W → EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      (P ∉ U → PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)))

variable {p : ℕ} [Fact p.Prime]

theorem det_loc (hX : EllipticTateModule.T.TateDeterminantCyclotomic) {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[p]} (hov : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) (P : Ideal Zb) (j : Qb →+* Ql p) :
    ∀ g ∈ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g).val.det * ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1 :=
  fun g hg => by
    rw [← (PadicHodge.trans p).eps j g]
    exact DeRhamReciprocity.N.CurveWithPrescribedPoles.DeterminantOfDualTateModule.det_dual_mul_cyclotomic_eq_one ρ (PadicHodge.res j g) (hX p M W e ρ hov hρ _ hg.2)

theorem off_U (hLN : SemistableCompatibility.T.SemistableRepLaws p) (hLW : SemistableCompatibility.T.WeilDeligneLaws p) (hX : EllipticTateModule.T.TateModuleExistence) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient)
    (hG : EllipticTateModule.T.GoodReductionBasics) (hC : EllipticTateModule.T.GoodReductionCrystalline) (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) (hB : T.CurveBigImage) (ι : Ql p ≃+* ℂ) {M : Fld}
    [NumberField M] {U : Set (Ideal Zb)} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]}
    (hM : Fd M) (hU : IsStableFinitePlaceSet M U) (hne : ∃ P ∈ U, (p : Zb) ∉ P) (hW : IsMultiplicativeOrdinaryCurve p M U W) (hρ : EllipticTateModule.Tate M W e ρ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) (hPU : P ∉ U) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) :
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧
      IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) := by
  obtain ⟨a, hga, hpa⟩ := hW.ord P hP hpP hPU
  have hrep : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hW.ovr).2.2.2.2 p).2 e ρ hρ).2.1
  have hirr : Irr (Gal M) (gen (EllipticTateModule.du ρ)) :=
    (h1 h0 p 2 2 M (EllipticTateModule.du ρ) (EllipticTateModule.du ρ) hW.ovr.fd hrep hrep (hB p M U W e ρ hM hU hne hW hρ)).2.1 M le_rfl
      hW.ovr.fd
  have hc := ((hC p M W e ρ P a hW.ovr hρ hirr hP hga hpP).2.1).2 j hj
  have p0 := SemistableCompatibility.OrdinaryLinePurity.ord_pure hLN hLW hT hX hG ι hW.ovr hρ hP hpP hga hpa hj hc (det_loc hD hW.ovr hρ P j)
  exact ⟨_, le_rfl, hc.1.1, (PhiModuleTheory.G.purityLaws_of_weilDeligneLaws p hLN hLW).of0 ι 1 2 _ _ p0, hc, p0⟩

end EllipticPurityManyPlaces

theorem ellipticPureOverP_of (hLN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) (hLW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (hX : EllipticTateModule.T.TateModuleExistence) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (hG : EllipticTateModule.T.GoodReductionBasics) (hC : EllipticTateModule.T.GoodReductionCrystalline) (h0 : DeRhamReciprocity.JointDensityDichotomy)
    (h1 : DeRhamReciprocity.JointDensityByDimension) (hB : T.CurveBigImage) (hZ : T.EllipticMonodromyOverP) : T.EllipticPureOverP := by
  intro p _ ι M _ U W e ρ hM hU hO hne hW hρ P hP hpP j hj
  by_cases hPU : P ∈ U
  · obtain ⟨H₀, hle, ho, hT0⟩ := (hZ p M U W e ρ hM hU hO hne hW hρ P hP hpP).2 hPU j hj
    obtain ⟨H, hH, hHo, hpure⟩ := SemistableCompatibility.RankTwoDualPurity.pure_two (hLN p) (hLW p) ι ho hT0 fun g hg =>
      EllipticPurityManyPlaces.det_loc hD hW.ovr hρ P j g (hle hg)
    exact ⟨H, hH.trans hle, hHo, hpure, fun h => absurd hPU h⟩
  · obtain ⟨H, a1, a2, a3, a4, a5⟩ :=
      EllipticPurityManyPlaces.off_U (hLN p) (hLW p) hX hD hT hG hC h0 h1 hB ι hM hU hne hW hρ hP hpP hPU hj
    exact ⟨H, a1, a2, a3, fun _ => ⟨a4, a5⟩⟩

theorem ellipticPureOverP'_of (hLN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) (hLW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (hX : EllipticTateModule.T.TateModuleExistence) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (hG : EllipticTateModule.T.GoodReductionBasics) (hC : EllipticTateModule.T.GoodReductionCrystalline) (h0 : DeRhamReciprocity.JointDensityDichotomy)
    (h1 : DeRhamReciprocity.JointDensityByDimension) (hB : T.CurveBigImage) (hZ : T.TateCurvePadicMonodromy) : EllipticPurityManyPlaces.EllipticPureOverPManyPlaces := by
  intro p _ ι M _ U W e ρ hM hU hne hW hρ P hP hpP j hj
  by_cases hPU : P ∈ U
  · obtain ⟨H₀, r, N, hle, ho, hr, hN0⟩ := hZ p M W e ρ P hW.ovr hρ hP hpP ((hW.mul P hP).2 hPU) j hj
    obtain ⟨H, hH, hHo, hpure⟩ := SemistableCompatibility.RankTwoDualPurity.exists_open_pureL_one_of_monodromy_ne_zero (hLN p) (hLW p) ι ho hr hN0 fun g hg =>
      EllipticPurityManyPlaces.det_loc hD hW.ovr hρ P j g (hle hg)
    exact ⟨H, hH.trans hle, hHo, hpure, fun h => absurd hPU h⟩
  · obtain ⟨H, a1, a2, a3, a4, a5⟩ :=
      EllipticPurityManyPlaces.off_U (hLN p) (hLW p) hX hD hT hG hC h0 h1 hB ι hM hU hne hW hρ hP hpP hPU hj
    exact ⟨H, a1, a2, a3, fun _ => ⟨a4, a5⟩⟩

theorem ellipticPureOverP_of_w (h : EllipticPurityManyPlaces.EllipticPureOverPManyPlaces) : T.EllipticPureOverP :=
  fun p _ ι M _ U W e ρ hM hU _ hne hW hρ => h p ι M U W e ρ hM hU hne hW hρ

end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem ellipticPureOverPLargeJ_of (hZ : T.TateCurveMonodromyLargeJ) (hB : T.CurveBigImage) (hX : EllipticTateModule.T.TateModuleExistence) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hT : EllipticTateModule.T.OrdinaryUnramifiedQuotient)
    (hG : EllipticTateModule.T.GoodReductionBasics) (hC : EllipticTateModule.T.GoodReductionCrystalline) (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) : T.EllipticPureOverPLargeJ := by
  intro p _
  obtain ⟨C, hZC⟩ := hZ p
  refine ⟨C, ?_⟩
  intro ι M _ U W e ρ hM hU hne hW norms_le_uniformBound hρ P hP hpP j hj
  by_cases hPU : P ∈ U
  · obtain ⟨H₀, hle, ho, -, -, -, hty⟩ := hZC M W e ρ P hW.ovr hρ hP hpP (norms_le_uniformBound P hPU hpP) j hj
    obtain ⟨H, hH, hHo, hpure⟩ := SemistableCompatibility.RankTwoDualPurity.pure_two (SemistableCompatibility.A.lawN p) (SemistableCompatibility.A.weilDeligneLaws_holds p) ι ho
      (hty H₀ le_rfl ho) fun g hg => EllipticPurityManyPlaces.det_loc hD hW.ovr hρ P j g (hle hg)
    exact ⟨H, hH.trans hle, hHo, hpure, fun h => absurd hPU h⟩
  · obtain ⟨H, a1, a2, a3, a4, a5⟩ :=
      EllipticPurityManyPlaces.off_U (SemistableCompatibility.A.lawN p) (SemistableCompatibility.A.weilDeligneLaws_holds p) hX hD hT hG hC h0 h1 hB ι hM hU hne hW hρ hP hpP hPU hj
    exact ⟨H, a1, a2, a3, fun _ => ⟨a4, a5⟩⟩

end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F

theorem blkSOf (hTo : DeRhamReciprocity.SharedTransferHypotheses) (hCh : DeRhamReciprocity.ExistsCrystallineAlgebraicCharacter) (hTw : DeRhamReciprocity.TwX) (hLS : SemistableCompatibility.T.SemistableLocalLaws) (hEs : EichlerShimuraIwahori.EsW) (hWd : EichlerShimuraIwahori.WdW)
    (hR1 : EichlerShimuraIwahori.R1) (hRD : EichlerShimuraIwahori.RDw) (hC : DeRhamReciprocity.CrystallineOverP₂) (hI : SemistableCompatibility.T.IrrBigB) (hSt : SemistableCompatibility.T.SteinbergBlockUnramifiedPure)
    (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : T.BlkSOf := by
  have hM : SemistableCompatibility.T.SphericalCrystallinePure := PhiModuleTheory.G.matOf hTo hCh hTw hLS hEs hWd hR1 hRD
  intro p _ ι M _ fd
  have hW : SemistableCompatibility.T.WeilDeligneLaws p := (hLS p).2.1
  have hP : SemistableCompatibility.T.PurityLaws p := (hLS p).2.2.2.1
  refine ⟨fun B₀ U a b Y π hU hB hN => ?_, fun P₀ m ε Y π hP₀ hp₀ hS => ?_⟩
  · have hs : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph π P :=
      fun P hPm hp => hB.sph P hPm (fun h => hU P h hp)
    exact
    { aut := hN.aut
      big := hN.big
      nz := hN.nz
      nzp := fun P hPm hp => iff_of_false (SteinbergLocalMonodromy.not_monodromyOverP (hT p) hW hP hPm hp fun j hj => by
          obtain ⟨H, h1, h2, -, -, h5⟩ :=
            SteinbergLocalMonodromy.sph_p hM hC hI hP (hL p) fd hB.aut hN.big hPm hp (hs P hPm hp) j hj
          exact ⟨H, h1, h2, h5⟩) (fun h => hU P h hp)
      sph := fun P hPm _ hPU => hB.sph P hPm hPU
      pure := hN.pure
      dr := fun P hPm hp => (hN.pcr P hPm hp).2
      pure_over_p := fun P hPm hp j hj => by
        obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
          SteinbergLocalMonodromy.sph_p hM hC hI hP (hL p) fd hB.aut hN.big hPm hp (hs P hPm hp) j hj
        exact ⟨H, h1, h2, h3, fun _ => ⟨h4, h5⟩⟩ }
  · refine ⟨π, ?_⟩
    have hoff := fun (P : Ideal Zb) (hPm : P.IsMaximal) (hp : (p : Zb) ∉ P) =>
      hSt p ι M P₀ m ε Y π fd hp₀ hS M le_rfl inferInstance P hPm hp
    have memp : ∀ P : Ideal Zb, Same (kp M) P₀ P → (p : Zb) ∈ P := fun P h => by
      obtain ⟨g, -, e⟩ := h
      rw [e]
      exact AttachedFormInertiaLemmas.natCast_mem_smul_of_mem g hp₀
    exact
    { aut := AttachedFormInertiaLemmas.attached_of_conjSelfDual_attached hS.aut
      big := hS.big
      nz := fun P hPm hp => iff_of_false (hoff P hPm hp).2 (fun h => hp (memp P h.2))
      nzp := fun P hPm hp => by
        by_cases hsm : Same (kp M) P₀ P
        · refine iff_of_true (fun j hj => ?_) ⟨hPm, hsm⟩
          obtain ⟨-, ht, hpl⟩ := hS.st P hPm hsm j hj
          obtain ⟨H, h1, h2, h3, -⟩ := SteinbergLocalMonodromy.st_loc hP ht hpl
          exact ⟨H, h1, h2, h3⟩
        · refine iff_of_false (SteinbergLocalMonodromy.not_monodromyOverP (ι := ι) (hT p) hW hP hPm hp fun j hj => ?_) (fun h => hsm h.2)
          obtain ⟨H, h1, h2, -, -, h5⟩ :=
            SteinbergLocalMonodromy.sph_p hM hC hI hP (hL p) fd hS.aut hS.big hPm hp (hS.sph P hPm hsm) j hj
          exact ⟨H, h1, h2, h5⟩
      sph := fun P hPm _ hPU => hS.sph P hPm (fun h => hPU ⟨hPm, h⟩)
      pure := fun P hPm hp => (hoff P hPm hp).1
      dr := hS.dr
      pure_over_p := fun P hPm hp j hj => by
        by_cases hsm : Same (kp M) P₀ P
        · obtain ⟨-, ht, hpl⟩ := hS.st P hPm hsm j hj
          obtain ⟨H, h1, h2, -, h4⟩ := SteinbergLocalMonodromy.st_loc hP ht hpl
          exact ⟨H, h1, h2, h4, fun h => absurd ⟨hPm, hsm⟩ h⟩
        · obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
            SteinbergLocalMonodromy.sph_p hM hC hI hP (hL p) fd hS.aut hS.big hPm hp (hS.sph P hPm hsm) j hj
          exact ⟨H, h1, h2, h3, fun _ => ⟨h4, h5⟩⟩ }

end SemistableCompatibility.I
end
end
section

namespace SemistableCompatibility
theorem tupCrv (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m) := tupCrv_of p (PeriodModule.perEig p)
end SemistableCompatibility
end
