import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistCharacterDivisibility
open IntegerNormCongruence
variable {p : ℕ} [Fact p.Prime]

theorem sQ_mul {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g h : H) : sQ s (g * h) = sQ s g * sQ s h := by
  simp [sQ, map_mul]

theorem sQ_one {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) : sQ s 1 = 1 := by simp [sQ]

theorem norm_sQ_le {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ‖sQ s g‖ ≤ 1 := by
  rw [sQ, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one _

theorem norm_pow_p (K : ℕ) : ‖(p : Ql p)‖ ^ K = (p : ℝ) ^ (-(K : ℤ)) := by
  rw [norm_p_eq, ← norm_pow, Padic.norm_p_pow]

theorem dvd_of_norm {n K : ℕ} (h : ‖(n : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) : p ^ K ∣ n := by
  have e : ‖(n : Ql p)‖ = ‖((n : ℤ) : ℚ_[p])‖ := by
    rw [← PadicAlgCl.norm_extends p]; simp
  rw [e, norm_pow_p] at h
  exact_mod_cast (Padic.norm_int_le_pow_iff_dvd (n : ℤ) K).1 h

theorem norm_of_dvd {n K : ℕ} (h : p ^ K ∣ n) : ‖(n : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  obtain ⟨t, rfl⟩ := h
  push_cast; rw [norm_mul, norm_pow]
  refine mul_le_of_le_one_right (by positivity) ?_
  have e : ‖(t : Ql p)‖ = ‖((t : ℤ) : ℚ_[p])‖ := by rw [← PadicAlgCl.norm_extends p]; simp
  rw [e]; exact Padic.norm_int_le_one _

theorem norm_nat_le (n : ℕ) : ‖(n : Ql p)‖ ≤ 1 := by
  simpa using norm_of_dvd (p := p) (K := 0) (one_dvd n)

theorem not_dvd_sq {c q q₀ : ℕ} {u v : Ql p} (hv : ‖v‖ ≤ 1) (huq : u * q = 1) (hu : Cg p (c + 1) (u * v) 1)
    (hv0 : v = q₀) (h0 : ¬ p ^ (c + 1) ∣ q₀ ^ 2 - 1) : ¬ p ^ (c + 1) ∣ q ^ 2 - 1 := by
  intro hq
  have hq0 : q ≠ 0 := by rintro rfl; simp at huq
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
  have h01 : 1 ≤ q₀ ^ 2 := by
    by_contra hc; rw [not_le] at hc; apply h0; rw [Nat.sub_eq_zero_of_le hc.le]; exact dvd_zero _
  apply h0; apply dvd_of_norm
  have e1 : (((q ^ 2 - 1 : ℕ) : ℕ) : Ql p) = (q : Ql p) ^ 2 - 1 := by push_cast [hq1]; ring
  have e0 : (((q₀ ^ 2 - 1 : ℕ) : ℕ) : Ql p) = (q₀ : Ql p) ^ 2 - 1 := by push_cast [h01]; ring
  have A := norm_of_dvd (p := p) hq; rw [e1] at A
  rw [e0]
  have hdiff : (q₀ : Ql p) - q = q * (u * v - 1) := by
    rw [hv0]; linear_combination (-(q₀ : Ql p)) * huq
  have B : ‖(q₀ : Ql p) - q‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := by
    unfold Cg at hu
    rw [hdiff, norm_mul]
    calc ‖(q : Ql p)‖ * ‖u * v - 1‖ ≤ 1 * ‖(p : Ql p)‖ ^ (c + 1) := mul_le_mul (norm_nat_le q) hu (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have e2 : (q₀ : Ql p) ^ 2 - 1 = ((q₀ : Ql p) - q) * ((q₀ : Ql p) + q) + ((q : Ql p) ^ 2 - 1) := by ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ A)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans B
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_nat_le q))
  rw [← hv0]; exact hv

theorem gal_sup_left (A B : Fld) : Gal (A ⊔ B) ≤ Gal A := by
  unfold Gal; rw [IntermediateField.fixingSubgroup_sup]; exact inf_le_left

theorem gal_sup_right (A B : Fld) : Gal (A ⊔ B) ≤ Gal B := by
  unfold Gal; rw [IntermediateField.fixingSubgroup_sup]; exact inf_le_right

end TwistCharacterDivisibility
end WeightedShifting
end
end
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ContinuityFrobeniusExistence
variable {p : ℕ} [Fact p.Prime]

theorem rep_one {m : ℕ} {F : Fld} {R' : Rep m (Ol p)} (h : IsRep (Gal F) R') : R' 1 = 1 := by
  have e := h.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at e
  exact left_eq_mul.1 e

theorem cont_fld {m : ℕ} {F : Fld} {R' : Rep m (Ol p)} (h : IsRep (Gal F) R') (K : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal M, g ∈ Gal F → ∀ i j,
      Cg p K (((R' g).val i j : Ol p) : Ql p) (((1 : Matrix (Fin m) (Fin m) (Ol p)) i j : Ol p) : Ql p) := by
  have hw := h.2 1 (one_mem _)
  set V : Set (Matrix (Fin m) (Fin m) (Ql p)) :=
    {A | ∀ i j, ‖A i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < ‖(p : Ql p)‖ ^ K} with hVd
  have hV : IsOpen V := by
    have e : V = ⋂ i, ⋂ j, {A : Matrix (Fin m) (Fin m) (Ql p) |
        ‖A i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < ‖(p : Ql p)‖ ^ K} := by ext; simp [hVd]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_norm.comp ((Continuous.matrix_elem continuous_id i j).sub continuous_const)) continuous_const
  have h1V : (AutomorphyLiftingStatement.gen R' 1).val ∈ V := by
    have e : AutomorphyLiftingStatement.gen R' 1 = 1 := by unfold AutomorphyLiftingStatement.gen; rw [rep_one h, map_one]
    rw [hVd, e]; intro i j; simp; exact pow_pos IntegerNormCongruence.norm_p_pos _
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 (hw (hV.mem_nhds h1V))
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨E, hE, fun g hg hgF i j => ?_⟩
  have h2 := hsub ⟨hEu hg, hgF⟩ i j
  unfold Cg
  by_cases hij : i = j <;> simp [AutomorphyLiftingStatement.gen, Matrix.one_apply, hij] at h2 ⊢ <;> exact h2.le

theorem frob_exists {F : Fld} [NumberField F] (w : Pl F) : ∃ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ :=
  DerivedPatching.LiftingTheoremHelpers.frob_ex w

end ContinuityFrobeniusExistence
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GenericTraceApproximation
open IntegerNormCongruence TwistCharacterDivisibility ContinuityFrobeniusExistence
variable {p : ℕ} [Fact p.Prime]

theorem gen_trace {m : ℕ} (R' : Rep m (Ol p)) (g : G) :
    (AutomorphyLiftingStatement.gen R' g).val.trace = (((R' g).val.trace : Ol p) : Ql p) := by
  simp [AutomorphyLiftingStatement.gen, Matrix.trace, map_sum]

theorem sQ_frob {F : Fld} [NumberField F] {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G}
    (hp : (p : 𝓞 F) ∉ w.asIdeal) (ho : TameTaylorWilesSystems.Ov w P) (hf : IsFrob F P φ) :
    sQ χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ql p) := by
  unfold sQ; rw [hχ.frob w P φ hp ho hf]; simp

theorem approx (hFA : FrobAp) {F : Fld} [NumberField F] [IsCMField F] {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀)
    {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {m : ℕ} {R' : Rep m (Ol p)} (hR : IsRep (Gal F) R') {c a₀ q₀ : ℕ}
    (h0 : ¬ p ^ (c + 1) ∣ q₀ ^ 2 - 1) {γ : G} (hγF : γ ∈ Gal F) (hγ : sQ χ γ = q₀) {S : Finset (Pl F)} (hS : OkS p S)
    (N : Fld) (hN : FiniteDimensional ℚ N) {E E' : Cf p} {K : ℕ} (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K)
    (hx : HeckeValuesNearTrace E₀ c (a₀ + 1) x true R') :
    ∃ (w : Pl F) (P : Ideal Zb) (φ : G) (o : OE E'), w ∈ ComparisonPlaces₃ p c E₀ S ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧
      NormFunctor.mkT E' K o = xv x w true 1 ∧ φ * γ ∈ Gal N ∧ Cg p (a₀ + 1) o (AutomorphyLiftingStatement.gen R' γ).val.trace := by
  obtain ⟨Mχ, fχ, hMχ⟩ := hχ.lc (c + 1)
  obtain ⟨MR, fR, hMR⟩ := cont_fld hR (a₀ + 1)
  haveI := fχ; haveI := fR; haveI := hN
  obtain ⟨w, P, φ, hwS, hcS, hc, hsp, hsp', hov, hfr, hφγ⟩ :=
    hFA F E₀ (N ⊔ Mχ ⊔ MR) S γ hB inferInstance hγF
  have hN' : φ * γ ∈ Gal N := gal_sup_left _ _ (gal_sup_left _ _ hφγ)
  have hχ' : φ * γ ∈ Gal Mχ := gal_sup_right _ _ (gal_sup_left _ _ hφγ)
  have hR' : φ * γ ∈ Gal MR := gal_sup_right _ _ hφγ
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hwS (hS.2 h)
  have hφF : φ ∈ Gal F := hfr.1
  have hφγF : φ * γ ∈ Gal F := mul_mem hφF hγF
  have hWc : w ∈ ComparisonPlaces₃ p c E₀ S := by
    refine ⟨hwS, hc, hsp, ?_⟩
    refine not_dvd_sq (u := sQ χ φ) (v := sQ χ γ) (norm_sQ_le _ _) ?_ ?_ hγ h0
    · rw [← sQ_frob hχ hpw hov hfr, ← sQ_mul, mul_inv_cancel, sQ_one]
    · rw [← sQ_mul]; exact hMχ _ hχ'
  obtain ⟨o, ho1, ho2⟩ := hx w hWc P φ hov hfr
  refine ⟨w, P, φ, o, hWc, hov, hfr, ho1, hN', ?_⟩
  have hγe : R' γ = R' φ⁻¹ * R' (φ * γ) := by
    rw [← hR.1 _ (inv_mem hφF) _ hφγF, inv_mul_cancel_left]
  refine cg_trans ho2 (cg_symm ?_)
  rw [gen_trace, gen_trace, hγe, Units.val_mul]
  exact cg_trace_mul _ _ _ (hMR _ hR' hφγF)

end GenericTraceApproximation
end WeightedShifting
end
end
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramDeterminantLowerBound
open IntegerNormCongruence GramNormCoordinates
variable {p : ℕ} [Fact p.Prime]

theorem gen_mul {m : ℕ} {H : Subgroup G} {R' : Rep m (Ol p)} (h : IsHom H R') {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    AutomorphyLiftingStatement.gen R' (x * y) = AutomorphyLiftingStatement.gen R' x * AutomorphyLiftingStatement.gen R' y := by
  unfold AutomorphyLiftingStatement.gen; rw [h x hx y hy, map_mul]

theorem norm_det_gen {m : ℕ} (R' : Rep m (Ol p)) (g : G) : ‖(AutomorphyLiftingStatement.gen R' g).val.det‖ = 1 := by
  have e : ∀ A : GL (Fin m) (Ol p), (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) A).val.det =
      ((A.val.det : Ol p) : Ql p) := by
    intro A
    show (RingHom.mapMatrix (algebraMap (Ol p) (Ql p)) A.val).det = algebraMap (Ol p) (Ql p) A.val.det
    exact (RingHom.map_det (algebraMap (Ol p) (Ql p)) A.val).symm
  have e1 : (AutomorphyLiftingStatement.gen R' g).val.det = (((R' g).val.det : Ol p) : Ql p) := e _
  have hu : ((R' g).val.det : Ol p) * ((R' g)⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h1 := norm_coe_padicClosureIntegers_le_one ((R' g).val.det)
  have h2 := norm_coe_padicClosureIntegers_le_one (((R' g)⁻¹).val.det)
  have h3 : ‖(((R' g).val.det : Ol p) : Ql p)‖ * ‖((((R' g)⁻¹).val.det : Ol p) : Ql p)‖ = 1 := by
    rw [← norm_mul]; exact_mod_cast congrArg (fun z : Ol p => ‖(z : Ql p)‖) hu |>.trans (by simp)
  rw [e1]
  by_contra hne
  have hlt : ‖(((R' g).val.det : Ol p) : Ql p)‖ < 1 := lt_of_le_of_ne h1 hne
  have : ‖(((R' g).val.det : Ol p) : Ql p)‖ * ‖((((R' g)⁻¹).val.det : Ol p) : Ql p)‖ < 1 :=
    calc _ ≤ ‖(((R' g).val.det : Ol p) : Ql p)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem gram_lower {m a₀ : ℕ} {F : Fld} {R' : Rep m (Ol p)} (hR : IsRep (Gal F) R') {σ : G} (hσ : σ ∈ Gal F)
    (g : Fin m × Fin m → G) (hg : ∀ k, g k ∈ Gal F)
    (hG : ‖(p : Ql p)‖ ^ a₀ ≤ ‖(Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g k * g l)).val.trace).det‖) :
    ‖(p : Ql p)‖ ^ a₀ ≤ ‖(Matrix.of fun l k => (AutomorphyLiftingStatement.gen R' (σ * g l * g k)).val.trace).det‖ := by
  have e1 : (Matrix.of fun l k => (AutomorphyLiftingStatement.gen R' (σ * g l * g k)).val.trace) =
      Matrix.of fun l k => ((AutomorphyLiftingStatement.gen R' σ).val * (AutomorphyLiftingStatement.gen R' (g l)).val * (AutomorphyLiftingStatement.gen R' (g k)).val).trace := by
    ext l k; simp only [Matrix.of_apply]
    rw [gen_mul hR.1 (mul_mem hσ (hg l)) (hg k), gen_mul hR.1 hσ (hg l)]; rfl
  have e2 : (Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g k * g l)).val.trace) =
      Matrix.of fun k l => ((AutomorphyLiftingStatement.gen R' (g k)).val * (AutomorphyLiftingStatement.gen R' (g l)).val).trace := by
    ext k l; simp only [Matrix.of_apply]; rw [gen_mul hR.1 (hg k) (hg l)]; rfl
  rw [e1, gram_norm _ _ (norm_det_gen R' σ)]
  rw [e2] at hG; exact hG

theorem cls_det_ne (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (hnull : (ultrafilterNullIdeal p U : Set (ℕ → Ol p)) = ultrafilterNullSequences p U)
    {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℕ → Ol p) (K : ℕ)
    (h : ∀ n, ¬ ‖(((Matrix.of fun i j => d i j n).det : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) :
    (Matrix.of fun i j => ultraproductClass U (d i j)).det ≠ 0 := by
  let ψ : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U := (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (UltraproductAlgebraicClosure p U)).comp
    ((algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))).comp (Ideal.Quotient.mk (ultrafilterNullIdeal p U)))
  have e : (Matrix.of fun i j => ultraproductClass U (d i j)) = ψ.mapMatrix (Matrix.of d) := by
    ext i j; rfl
  rw [e, ← RingHom.map_det]
  intro h0
  have h1 : Ideal.Quotient.mk (ultrafilterNullIdeal p U) (Matrix.of d).det = 0 := by
    apply IsFractionRing.injective ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))
    apply (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (UltraproductAlgebraicClosure p U)).injective
    simpa [ψ] using h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1
  have hs : (Matrix.of d).det ∈ ultrafilterNullSequences p U := by rw [← hnull]; exact h1
  obtain ⟨n, hn⟩ := (hs K).exists
  have eD : (Matrix.of d).det n = (Matrix.of fun i j => d i j n).det := by
    exact RingHom.map_det (Pi.evalRingHom (fun _ : ℕ => Ol p) n) (Matrix.of d)
  exact h n (eD ▸ hn)

end GramDeterminantLowerBound
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ClassDeterminantNonvanishing
open IntegerNormCongruence TwistCharacterDivisibility ContinuityFrobeniusExistence GenericTraceApproximation GramDeterminantLowerBound

theorem sQ_eq_one_of_mem_Hinf {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {g : G}
    (hg : g ∈ FramedDeformation.CyclotomicTowerGroup p F) : sQ χ g = 1 := by
  simp [sQ, hχ.inf g hg]

theorem sq_lt {a b a' b' : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a' ≤ a) (hb' : b' ≤ b) : a' ^ 2 + b' ^ 2 < (a + b) ^ 2 := by
  nlinarith [Nat.mul_le_mul ha' ha', Nat.mul_le_mul hb' hb', Nat.mul_pos ha hb]

theorem final_det {p : ℕ} [Fact p.Prime] {m a₀ : ℕ} {F : Fld} {R' : Rep m (Ol p)} (hR : IsRep (Gal F) R') {σ : G}
    (hσ : σ ∈ Gal F) (g : Fin m × Fin m → G) (hg : ∀ k, g k ∈ Gal F)
    (hG : ‖(p : Ql p)‖ ^ a₀ ≤ ‖(Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g k * g l)).val.trace).det‖)
    (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (hnull : (ultrafilterNullIdeal p U : Set (ℕ → Ol p)) = ultrafilterNullSequences p U)
    (d : Fin m × Fin m → Fin m × Fin m → ℕ → Ol p)
    (hd : ∀ l k n, Cg p (a₀ + 1) ((d l k n : Ol p) : Ql p) (AutomorphyLiftingStatement.gen R' (σ * g l * g k)).val.trace) :
    (Matrix.of fun l k => ultraproductClass U (d l k)).det ≠ 0 := by
  refine cls_det_ne U hnull d (a₀ + 1) fun n => ?_
  refine not_small (gram_lower hR hσ g hg hG) ?_
  have eT : (Matrix.of fun l k => (AutomorphyLiftingStatement.gen R' (σ * g l * g k)).val.trace).det =
      (((Matrix.of fun l k => (R' (σ * g l * g k)).val.trace).det : Ol p) : Ql p) := by
    rw [show (((Matrix.of fun l k => (R' (σ * g l * g k)).val.trace).det : Ol p) : Ql p) =
      algebraMap (Ol p) (Ql p) (Matrix.of fun l k => (R' (σ * g l * g k)).val.trace).det from rfl, RingHom.map_det]
    congr 1; ext l k; exact gen_trace R' _
  rw [eT]
  refine cg_det (a₀ + 1) _ _ fun l k => ?_
  have := hd l k n
  rw [gen_trace] at this
  exact this

end ClassDeterminantNonvanishing
open IntegerNormCongruence TwistCharacterDivisibility ContinuityFrobeniusExistence GenericTraceApproximation GramDeterminantLowerBound ClassDeterminantNonvanishing

theorem bdF_of (hGD : GramDim) : BdFOf := by
  intro hFA hCyc hUO hLL
  intro a b F _ _ p _ ι E₀ E R' g₁ a₀ c j₀ ha hb hB hBig hE hR hG
  by_contra hne
  have hex : ∀ n : ℕ, ∃ (S : Finset (Pl F)) (K k : ℕ) (E' : Cf p) (hE' : E ≤ E')
      (x : MvPolynomial (IxG (a + b) S) (OE E) →+* FramedDeformation.Trc E' K) (J₁ J₂ : ℤ → Type) (i₁ : ∀ j, Fintype (J₁ j))
      (i₂ : ∀ j, Fintype (J₂ j)) (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) S) (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) S),
      n ≤ K ∧ OkS p S ∧ IsIntegersAlgebraMap hE' x ∧ HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' ∧ KillP (SpV E₀) x (bdI j₀ k X₁ X₂) := by
    intro n
    by_contra h
    exact hne ⟨n, fun S K k E' hE' x J₁ J₂ i₁ i₂ X₁ X₂ hK hS hLx hN hKill =>
      h ⟨S, K, k, E', hE', x, J₁, J₂, i₁, i₂, X₁, X₂, hK, hS, hLx, hN, hKill⟩⟩
  choose S Kn k E' hE' x J₁ J₂ i₁ i₂ X₁ X₂ hK hS hLx hN hKill using hex
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ with hUd
  have hUc : (U : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  obtain ⟨hnull, hprime, -⟩ := hUO p U hUc
  haveI := hprime
  have hT : Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop :=
    Filter.tendsto_atTop_mono hK (Filter.tendsto_id.mono_left (hUc.trans Nat.cofinite_eq_atTop.le))
  have hBig1 : IsLargePrimeExponent F p c 1 := by
    obtain ⟨w, hw, h⟩ := hBig; exact ⟨w, hw, fun e he he1 => h e he (by omega)⟩
  obtain ⟨a', b', A₁, A₂, N, ha', hb', -, -, hNf, hNA, htr⟩ := hLL a b F p ι E₀ c j₀ S U E E' hE' Kn k x J₁ J₂ i₁ i₂
    X₁ X₂ ha hb hB hBig1 hE hS hUc hT hLx (Filter.Eventually.of_forall hKill)
  obtain ⟨χ, hχ⟩ := hCyc F p
  obtain ⟨w₀, hp₀, hw₀⟩ := hBig
  obtain ⟨P₀, φ₀, ho₀, hf₀⟩ := frob_exists w₀
  have hσF : φ₀⁻¹ ∈ Gal F := inv_mem hf₀.1
  have hσ : sQ χ φ₀⁻¹ = (Ideal.absNorm w₀.asIdeal : Ql p) := sQ_frob hχ hp₀ ho₀ hf₀
  have h0 : ¬ p ^ (c + 1) ∣ Ideal.absNorm w₀.asIdeal ^ 2 - 1 := by simpa using hw₀ 1 one_pos (by norm_num)
  have hgF : ∀ k, g₁ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG.1 k)).1
  have hg1 : ∀ k, sQ χ (g₁ k) = 1 := fun k => sQ_eq_one_of_mem_Hinf hχ (hG.1 k)
  let γ : (Fin (a + b) × Fin (a + b)) × (Fin (a + b) × Fin (a + b)) → G := fun lk => φ₀⁻¹ * g₁ lk.1 * g₁ lk.2
  have hγF : ∀ lk, γ lk ∈ Gal F := fun lk => mul_mem (mul_mem hσF (hgF _)) (hgF _)
  have hγ : ∀ lk, sQ χ (γ lk) = (Ideal.absNorm w₀.asIdeal : Ql p) := fun lk => by
    simp only [γ, sQ_mul, hg1, mul_one, hσ]
  have hap := fun lk n => approx hFA hB hχ hR h0 (hγF lk) (hγ lk) (hS n) (N n) (hNf n) (x n) (hN n)
  choose w P φ o hWc hov hfr ho hNφ hcg using hap
  let φs : (Fin (a + b) × Fin (a + b)) × (Fin (a + b) × Fin (a + b)) → ℕ → Gal F := fun lk n => ⟨φ lk n, (hfr lk n).1⟩
  let γs : (Fin (a + b) × Fin (a + b)) × (Fin (a + b) × Fin (a + b)) → ℕ → Gal F := fun lk _ => ⟨γ lk, hγF lk⟩
  have hA : ∀ lk, A₁ (γs lk) = A₁ (φs lk)⁻¹ ∧ A₂ (γs lk) = A₂ (φs lk)⁻¹ := by
    intro lk
    obtain ⟨h1, h2⟩ := hNA (φs lk * γs lk) (fun n => hNφ lk n)
    have e : γs lk = (φs lk)⁻¹ * (φs lk * γs lk) := by group
    constructor
    · rw [e, map_mul, h1, mul_one]
    · rw [e, map_mul, h2, mul_one]
  have htr' : ∀ lk, (A₁ (γs lk)).trace + (A₂ (γs lk)).trace = ultraproductClass U fun n => integersInclusion (E' n) (o lk n) := by
    intro lk
    rw [(hA lk).1, (hA lk).2]
    exact htr (fun n => w lk n) (fun n => P lk n) (φs lk) (o lk) fun n => ⟨hWc lk n, hov lk n, hfr lk n, ho lk n⟩
  let u : Fin (a + b) × Fin (a + b) → ℕ → Gal F := fun k _ => ⟨g₁ k, hgF k⟩
  let v : Fin (a + b) × Fin (a + b) → ℕ → Gal F := fun l _ => ⟨φ₀⁻¹ * g₁ l, mul_mem hσF (hgF l)⟩
  have hvu : ∀ l k, v l * u k = γs (l, k) := fun l k => rfl
  refine absurd ((hGD (UltraproductAlgebraicClosure p U) (ℕ → Gal F) (a + b) u v).1 a' b' A₁ A₂ ?_) (not_le.2 (sq_lt ha hb ha' hb'))
  have e : (Matrix.of fun l k => (A₁ (v l * u k)).trace + (A₂ (v l * u k)).trace) =
      Matrix.of fun l k => ultraproductClass U (fun n => integersInclusion (E' n) (o (l, k) n)) := by
    ext l k; simp only [Matrix.of_apply]; rw [hvu]; exact htr' (l, k)
  rw [e]
  exact final_det hR hσF g₁ hgF hG.2 U hnull (fun l k n => integersInclusion (E' n) (o (l, k) n)) fun l k n => hcg (l, k) n

end WeightedShifting

end
end
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CongruenceNondivisibility
open IntegerNormCongruence TwistCharacterDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem cg_refl (K : ℕ) (x : Ql p) : Cg p K x x := by
  unfold Cg; rw [sub_self, norm_zero]; positivity

theorem cg_add {K : ℕ} {a b c d : Ql p} (h1 : Cg p K a b) (h2 : Cg p K c d) : Cg p K (a + c) (b + d) := by
  unfold Cg at *
  have e : a + c - (b + d) = (a - b) + (c - d) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem cg_mul {K : ℕ} {a b c d : Ql p} (h1 : Cg p K a b) (h2 : Cg p K c d) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    Cg p K (a * c) (b * d) := by
  unfold Cg at *
  have e : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans h1

theorem cg_sum {K : ℕ} {ι : Type} (s : Finset ι) (a b : ι → Ql p) (h : ∀ i ∈ s, Cg p K (a i) (b i)) :
    Cg p K (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cg_refl K (0 : Ql p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact cg_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem norm_ge_of_cg {a : ℕ} {o t : Ql p} (ht : ‖(p : Ql p)‖ ^ a ≤ ‖t‖) (h : Cg p (a + 1) o t) :
    ‖(p : Ql p)‖ ^ a ≤ ‖o‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ‖t - o‖ < ‖(p : Ql p)‖ ^ a := by
    unfold Cg at h; rw [norm_sub_rev]; exact lt_of_le_of_lt h (pow_succ_lt a)
  have h2 : ‖t‖ ≤ max ‖t - o‖ ‖o‖ := by
    calc ‖t‖ = ‖(t - o) + o‖ := by rw [sub_add_cancel]
      _ ≤ max ‖t - o‖ ‖o‖ := IsUltrametricDist.norm_add_le_max _ _
  exact absurd (lt_of_le_of_lt h2 (max_lt h1 hlt)) (not_lt.2 ht)

theorem cancel {E' : Cf p} {K a₀ : ℕ} (o z : OE E') (ho : ‖(p : Ql p)‖ ^ a₀ ≤ ‖(o : Ql p)‖)
    (h : NormFunctor.mkT E' K o * NormFunctor.mkT E' K z = 0) : NormFunctor.mkT E' (K - a₀) z = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rcases le_or_gt K a₀ with hK | hK
  · rw [Nat.sub_eq_zero_of_le hK, pow_zero]; exact one_dvd _
  have hp0 : 0 < ‖(p : Ql p)‖ := norm_p_pos
  have hc : (((p : OE E') ^ (K - a₀) : OE E') : Ql p) = (p : Ql p) ^ (K - a₀) := by simp
  refine LocalLiftingRing.dvd_of_norm ?_ ?_
  · rw [hc]; exact pow_ne_zero _ LocalLiftingRing.l_ne
  rw [hc, norm_pow]
  have e : ‖(o : Ql p)‖ * ‖(z : Ql p)‖ = ‖(p : Ql p)‖ ^ K * ‖(t : Ql p)‖ := by
    have := congrArg (fun x : OE E' => ‖(x : Ql p)‖) ht
    simpa [norm_mul, norm_pow] using this
  have ht1 := LocalLiftingRing.nle t
  have hpow : ‖(p : Ql p)‖ ^ K = ‖(p : Ql p)‖ ^ (K - a₀) * ‖(p : Ql p)‖ ^ a₀ := by
    rw [← pow_add, Nat.sub_add_cancel hK.le]
  have hopos : 0 < ‖(o : Ql p)‖ := lt_of_lt_of_le (pow_pos hp0 _) ho
  refine le_of_mul_le_mul_left ?_ hopos
  calc ‖(o : Ql p)‖ * ‖(z : Ql p)‖ = ‖(p : Ql p)‖ ^ K * ‖(t : Ql p)‖ := e
    _ ≤ ‖(p : Ql p)‖ ^ K := mul_le_of_le_one_right (by positivity) ht1
    _ = ‖(p : Ql p)‖ ^ (K - a₀) * ‖(p : Ql p)‖ ^ a₀ := hpow
    _ ≤ ‖(p : Ql p)‖ ^ (K - a₀) * ‖(o : Ql p)‖ := mul_le_mul_of_nonneg_left ho (by positivity)
    _ = ‖(o : Ql p)‖ * ‖(p : Ql p)‖ ^ (K - a₀) := mul_comm _ _

theorem tr_lift {m K M : ℕ} {E' : Cf p} {X : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} {Y : Matrix (Fin m) (Fin m) (Ql p)}
    (h : ∀ i i', ∃ o : OE E', NormFunctor.mkT E' K o = X i i' ∧ Cg p M o (Y i i')) :
    ∃ o : OE E', NormFunctor.mkT E' K o = X.trace ∧ Cg p M o Y.trace := by
  choose o ho1 ho2 using h
  refine ⟨∑ i, o i i, ?_, ?_⟩
  · rw [map_sum]; simp only [Matrix.trace, Matrix.diag, ho1]
  · simp only [Matrix.trace, Matrix.diag]; push_cast
    exact cg_sum _ _ _ fun i _ => ho2 i i

theorem not_congr_one_of_not_dvd {n c : ℕ} (h : ¬ p ^ (c + 1) ∣ n - 1) : ¬ Cg p (c + 1) (n : Ql p) 1 := by
  intro hc
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simp : p ^ (c + 1) ∣ 0 - 1) h
    · exact hn
  apply h
  apply dvd_of_norm
  unfold Cg at hc
  rwa [Nat.cast_sub hn, Nat.cast_one]

theorem not_dvd_gen {c q : ℕ} {u v : Ql p} (hu1 : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (huq : u * q = 1)
    (hu : Cg p (c + 1) (u * v) 1) (h0 : ¬ Cg p (c + 1) (v ^ 2) 1) : ¬ p ^ (c + 1) ∣ q ^ 2 - 1 := by
  intro hq
  have hq0 : q ≠ 0 := by rintro rfl; simp at huq
  have hq2 : Cg p (c + 1) ((q : Ql p) ^ 2) 1 := by
    have := norm_of_dvd (p := p) hq
    unfold Cg
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)), Nat.cast_pow, Nat.cast_one] at this
  have huv : ‖u * v‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hu1 (norm_nonneg _) hv
  have h2 := cg_mul hu hu huv (by simp : ‖(1 : Ql p)‖ ≤ 1)
  rw [one_mul, ← sq] at h2
  have hqn : ‖(q : Ql p) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_nat_le q)
  have h3 := cg_mul (cg_refl (c + 1) ((q : Ql p) ^ 2)) h2 hqn (by simp : ‖(1 : Ql p)‖ ≤ 1)
  rw [mul_one] at h3
  have ev : v ^ 2 = (q : Ql p) ^ 2 * (u * v) ^ 2 := by
    have e1 : v = (q : Ql p) * (u * v) := by rw [← mul_assoc, mul_comm (q : Ql p) u, huq, one_mul]
    conv_lhs => rw [e1]
    ring
  apply h0
  rw [ev]
  exact cg_trans h3 hq2

theorem off_third {c : ℕ} {sg u n : Ql p} (hsg : Cg p (c + 1) (sg ^ 2) 1) (hun : u * n = 1) (hsg1 : ‖sg‖ ≤ 1)
    (hu1 : ‖u‖ ≤ 1) (hn1 : ‖n‖ ≤ 1) (hn : ¬ Cg p (c + 1) (n ^ 2) 1) : ¬ Cg p (c + 1) ((sg * u) ^ 2) 1 := by
  intro hx
  have hx1 : ‖(sg * u) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_mul]; exact pow_le_one₀ (by positivity) (mul_le_one₀ hsg1 (norm_nonneg _) hu1)
  have hn2 : ‖n ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn1
  have h3 := cg_mul hx (cg_refl (c + 1) (n ^ 2)) hx1 hn2
  have ev : (sg * u) ^ 2 * n ^ 2 = sg ^ 2 := by
    have e1 : (sg * u) ^ 2 * n ^ 2 = sg ^ 2 * (u * n) ^ 2 := by ring
    rw [e1, hun, one_pow, mul_one]
  rw [ev, one_mul] at h3
  exact hn (cg_trans (cg_symm h3) hsg)

end CongruenceNondivisibility
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PlacesOverPrimeAgreement
open IntegerNormCongruence TwistCharacterDivisibility ContinuityFrobeniusExistence GenericTraceApproximation CongruenceNondivisibility
variable {p : ℕ} [Fact p.Prime]

theorem finite_placesAbove₂ (F : Fld) [NumberField F] : (UnitaryTraceFormula.ovP F p).Finite := by
  have hp : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hp
  refine (Ideal.finite_factors hI).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem agree (hFA : FrobAp) {F : Fld} [NumberField F] [IsCMField F] {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀)
    {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {m c K : ℕ} {S : Finset (Pl F)} {E' : Cf p}
    {ρ ρ' : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} (hρ : IsHom (Gal F) ρ) (hs : LocalLiftingRing.Sm (Gal F) ρ)
    (hρ' : IsHom (Gal F) ρ') (hs' : LocalLiftingRing.Sm (Gal F) ρ')
    (hW : ∀ w ∈ ComparisonPlaces₃ p c E₀ S, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).trace = (ρ' φ⁻¹).trace)
    {γ : G} (hγF : γ ∈ Gal F) (hγ : ¬ Cg p (c + 1) (sQ χ γ ^ 2) 1) : (ρ γ).trace = (ρ' γ).trace := by
  obtain ⟨Mχ, fχ, hMχ⟩ := hχ.lc (c + 1)
  obtain ⟨N1, f1, hN1⟩ := hs
  obtain ⟨N2, f2, hN2⟩ := hs'
  have := fχ; have := f1; have := f2
  obtain ⟨w, P, φ, hwS, hcS, hc, hsp, hsp', hov, hfr, hφγ⟩ :=
    hFA F E₀ (N1 ⊔ N2 ⊔ Mχ) (S ∪ (finite_placesAbove₂ (p := p) F).toFinset) γ hB inferInstance hγF
  have h1 : φ * γ ∈ Gal N1 := gal_sup_left _ _ (gal_sup_left _ _ hφγ)
  have h2 : φ * γ ∈ Gal N2 := gal_sup_right _ _ (gal_sup_left _ _ hφγ)
  have h3 : φ * γ ∈ Gal Mχ := gal_sup_right _ _ hφγ
  have hwS' : w ∉ S := fun h => hwS (Finset.mem_union_left _ h)
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hwS (Finset.mem_union_right _ ((finite_placesAbove₂ F).mem_toFinset.2 h))
  have hφF : φ ∈ Gal F := hfr.1
  have hφγF : φ * γ ∈ Gal F := mul_mem hφF hγF
  have hWc : w ∈ ComparisonPlaces₃ p c E₀ S := by
    refine ⟨hwS', hc, hsp, ?_⟩
    refine not_dvd_gen (u := sQ χ φ) (v := sQ χ γ) (norm_sQ_le _ _) (norm_sQ_le _ _) ?_ ?_ hγ
    · rw [← sQ_frob hχ hpw hov hfr, ← sQ_mul, mul_inv_cancel, sQ_one]
    · rw [← sQ_mul]; exact hMχ _ h3
  have e : ∀ r : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K), IsHom (Gal F) r → r (φ * γ) = 1 → r γ = r φ⁻¹ := by
    intro r hr h1r
    rw [show γ = φ⁻¹ * (φ * γ) by group, hr _ (inv_mem hφF) _ hφγF, h1r, mul_one]
  rw [e ρ hρ (hN1 _ hφγF h1), e ρ' hρ' (hN2 _ hφγF h2)]
  exact hW w hWc P φ hov hfr

end PlacesOverPrimeAgreement
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceAgreementReduction
open IntegerNormCongruence TwistCharacterDivisibility ContinuityFrobeniusExistence GenericTraceApproximation GramDeterminantLowerBound GramTraceIdentity CongruenceNondivisibility
variable {p : ℕ} [Fact p.Prime]

def yE {m : ℕ} (σ g : G) (g₁ : Fin m × Fin m → G) : (Fin m × Fin m) ⊕ Unit → G :=
  Sum.elim (fun l => σ * g₁ l) (fun _ => g * σ⁻¹)
def zE {m : ℕ} (σ : G) (g₁ : Fin m × Fin m → G) : (Fin m × Fin m) ⊕ Unit → G :=
  Sum.elim (fun k => g₁ k) (fun _ => σ)

theorem off_W {F : Fld} [NumberField F] [IsCMField F] {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {m a₀ c K : ℕ} {E' : Cf p}
    {R' : Rep m (Ol p)} {g₁ : Fin m × Fin m → G} {ρ ρ' : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)}
    (hBig : IsLargePrimeExponent F p c 2) (hR : IsRep (Gal F) R') (hG : RepGramDetValuationLe F R' a₀ g₁) (hρ : IsHom (Gal F) ρ)
    (hρ' : IsHom (Gal F) ρ') (hN : RepCongruentModPrimePow F (a₀ + 1) ρ R')
    (agr : ∀ γ ∈ Gal F, ¬ Cg p (c + 1) (sQ χ γ ^ 2) 1 → (ρ γ).trace = (ρ' γ).trace) {g : G} (hg : g ∈ Gal F)
    (hgW : Cg p (c + 1) (sQ χ g ^ 2) 1) :
    truncationReduction₂ E' (Nat.sub_le K a₀) (ρ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) (ρ' g).trace := by
  obtain ⟨w₀, hp₀, hw₀⟩ := hBig
  obtain ⟨P₀, φ₀, ho₀, hf₀⟩ := frob_exists w₀
  have hσF : φ₀⁻¹ ∈ Gal F := inv_mem hf₀.1
  have hσ : sQ χ φ₀⁻¹ = (Ideal.absNorm w₀.asIdeal : Ql p) := sQ_frob hχ hp₀ ho₀ hf₀
  have h2 : ¬ Cg p (c + 1) ((Ideal.absNorm w₀.asIdeal : Ql p) ^ 2) 1 := by
    have := not_congr_one_of_not_dvd (p := p) (hw₀ 1 one_pos (by norm_num)); simpa using this
  have h4 : ¬ Cg p (c + 1) ((Ideal.absNorm w₀.asIdeal : Ql p) ^ 4) 1 := by
    have := not_congr_one_of_not_dvd (p := p) (hw₀ 2 two_pos le_rfl); simpa using this
  have hgF : ∀ k, g₁ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG.1 k)).1
  have hg1 : ∀ k, sQ χ (g₁ k) = 1 := fun k => by simp [sQ, hχ.inf _ (hG.1 k)]
  have huN : sQ χ (φ₀⁻¹)⁻¹ * (Ideal.absNorm w₀.asIdeal : Ql p) = 1 := by
    rw [← hσ, ← sQ_mul, inv_mul_cancel, sQ_one]
  have hYF : ∀ a, yE φ₀⁻¹ g g₁ a ∈ Gal F := by
    rintro (l | u)
    · exact mul_mem hσF (hgF l)
    · exact mul_mem hg (inv_mem hσF)
  have hZF : ∀ b, zE φ₀⁻¹ g₁ b ∈ Gal F := by
    rintro (k | u)
    · exact hgF k
    · exact hσF
  have hprod : ∀ r : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K), IsHom (Gal F) r → ∀ a b,
      r (yE φ₀⁻¹ g g₁ a) * r (zE φ₀⁻¹ g₁ b) = r (yE φ₀⁻¹ g g₁ a * zE φ₀⁻¹ g₁ b) :=
    fun r hr a b => (hr _ (hYF a) _ (hZF b)).symm
  have hagr : ∀ a b, (a, b) ≠ (Sum.inr (), Sum.inr ()) →
      (ρ (yE φ₀⁻¹ g g₁ a * zE φ₀⁻¹ g₁ b)).trace = (ρ' (yE φ₀⁻¹ g g₁ a * zE φ₀⁻¹ g₁ b)).trace := by
    rintro (l | u) (k | v) h
    · refine agr _ (mul_mem (hYF _) (hZF _)) ?_
      simp only [yE, zE, Sum.elim_inl]
      rw [sQ_mul, sQ_mul, hg1, hg1, mul_one, mul_one, hσ]; exact h2
    · refine agr _ (mul_mem (hYF _) (hZF _)) ?_
      simp only [yE, zE, Sum.elim_inl, Sum.elim_inr]
      rw [sQ_mul, sQ_mul, hg1, mul_one, hσ]
      have e : ((Ideal.absNorm w₀.asIdeal : Ql p) * (Ideal.absNorm w₀.asIdeal : Ql p)) ^ 2 =
        (Ideal.absNorm w₀.asIdeal : Ql p) ^ 4 := by ring
      rw [e]; exact h4
    · refine agr _ (mul_mem (hYF _) (hZF _)) ?_
      simp only [yE, zE, Sum.elim_inl, Sum.elim_inr]
      rw [sQ_mul, sQ_mul, hg1, mul_one]
      exact off_third hgW huN (norm_sQ_le _ _) (norm_sQ_le _ _) (norm_nat_le _) h2
    · exact absurd rfl h
  set Y : (Fin m × Fin m) ⊕ Unit → G := yE φ₀⁻¹ g g₁ with hYd
  set Z : (Fin m × Fin m) ⊕ Unit → G := zE φ₀⁻¹ g₁ with hZd
  have hgram : tracePairGramMatrix (fun a => ρ (Y a)) (fun b => ρ (Z b)) = tracePairGramMatrix (fun a => ρ' (Y a)) (fun b => ρ' (Z b)) := by
    ext l k; simp only [tracePairGramMatrix, Matrix.of_apply]; rw [hprod ρ hρ, hprod ρ' hρ']; exact hagr _ _ (by simp)
  have hr : ∀ l, (ρ (Y (Sum.inr ())) * ρ (Z (Sum.inl l))).trace = (ρ' (Y (Sum.inr ())) * ρ' (Z (Sum.inl l))).trace := by
    intro l; rw [hprod ρ hρ, hprod ρ' hρ']; exact hagr _ _ (by simp)
  have hc : ∀ k, (ρ (Y (Sum.inl k)) * ρ (Z (Sum.inr ()))).trace = (ρ' (Y (Sum.inl k)) * ρ' (Z (Sum.inr ()))).trace := by
    intro k; rw [hprod ρ hρ, hprod ρ' hρ']; exact hagr _ _ (by simp)
  have hcorner : ∀ r : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K), IsHom (Gal F) r →
      (r (Y (Sum.inr ())) * r (Z (Sum.inr ()))).trace = (r g).trace := by
    intro r hr'; rw [hprod r hr']; simp [Y, Z, yE, zE]
  have key : (tracePairGramMatrix (fun a => ρ (Y a)) (fun b => ρ (Z b))).det * (ρ g).trace =
      (tracePairGramMatrix (fun a => ρ (Y a)) (fun b => ρ (Z b))).det * (ρ' g).trace := by
    have eq1 := tr_ident (fun a => ρ (Y a)) (fun b => ρ (Z b))
    have eq2 := tr_ident (fun a => ρ' (Y a)) (fun b => ρ' (Z b))
    beta_reduce at eq1 eq2
    rw [hcorner ρ hρ] at eq1
    rw [hcorner ρ' hρ', ← hgram] at eq2
    rw [eq1, eq2]
    simp only [hr, hc]
  have hlift : ∀ h ∈ Gal F, ∃ o : OE E', NormFunctor.mkT E' K o = (ρ h).trace ∧ Cg p (a₀ + 1) o (AutomorphyLiftingStatement.gen R' h).val.trace :=
    fun h hh => tr_lift (hN h hh)
  choose d hd1 hd2 using fun l k => hlift (φ₀⁻¹ * g₁ l * g₁ k) (mul_mem (mul_mem hσF (hgF l)) (hgF k))
  have ho1 : NormFunctor.mkT E' K (Matrix.of fun l k => d l k).det = (tracePairGramMatrix (fun a => ρ (Y a)) (fun b => ρ (Z b))).det := by
    rw [RingHom.map_det]; congr 1; ext l k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hd1]
    simp only [tracePairGramMatrix, Matrix.of_apply]; rw [hprod ρ hρ]; rfl
  have eT : (Matrix.of fun l k => (AutomorphyLiftingStatement.gen R' (φ₀⁻¹ * g₁ l * g₁ k)).val.trace).det =
      (((Matrix.of fun l k => (R' (φ₀⁻¹ * g₁ l * g₁ k)).val.trace).det : Ol p) : Ql p) := by
    rw [show (((Matrix.of fun l k => (R' (φ₀⁻¹ * g₁ l * g₁ k)).val.trace).det : Ol p) : Ql p) =
      algebraMap (Ol p) (Ql p) (Matrix.of fun l k => (R' (φ₀⁻¹ * g₁ l * g₁ k)).val.trace).det from rfl, RingHom.map_det]
    congr 1; ext l k; exact gen_trace R' _
  have eo : (((Matrix.of fun l k => d l k).det : OE E') : Ql p) =
      (((Matrix.of fun l k => integersInclusion E' (d l k)).det : Ol p) : Ql p) := by
    show ((integersInclusion E' (Matrix.of fun l k => d l k).det : Ol p) : Ql p) = _
    rw [RingHom.map_det]; rfl
  have hcg : Cg p (a₀ + 1) (((Matrix.of fun l k => d l k).det : OE E') : Ql p)
      (Matrix.of fun l k => (AutomorphyLiftingStatement.gen R' (φ₀⁻¹ * g₁ l * g₁ k)).val.trace).det := by
    rw [eT, eo]
    refine cg_det (a₀ + 1) _ _ fun l k => ?_
    have := hd2 l k
    rw [gen_trace] at this
    exact this
  have ho2 := norm_ge_of_cg (gram_lower hR hσF g₁ hgF hG.2) hcg
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((ρ g).trace - (ρ' g).trace)
  have hz' : NormFunctor.mkT E' K z = (ρ g).trace - (ρ' g).trace := hz
  have hmul : NormFunctor.mkT E' K (Matrix.of fun l k => d l k).det * NormFunctor.mkT E' K z = 0 := by
    rw [ho1, hz', mul_sub, key, sub_self]
  have hfin := cancel _ z ho2 hmul
  rw [← sub_eq_zero, ← map_sub, ← hz']
  exact hfin

end TraceAgreementReduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem trEq_of : TrEqOf := by
  intro hFA hCyc m F _ _ p _ E₀ a₀ c K S E' R' g₁ ρ ρ' hB hBig hR hG hρ h1 hsm hρ' h1' hsm' hN hW g hg
  obtain ⟨χ, hχ⟩ := hCyc F p
  have agr : ∀ γ ∈ Gal F, ¬ Cg p (c + 1) (sQ χ γ ^ 2) 1 → (ρ γ).trace = (ρ' γ).trace :=
    fun γ hγF hγ => PlacesOverPrimeAgreement.agree hFA hB hχ hρ hsm hρ' hsm' hW hγF hγ
  by_cases hgW : Cg p (c + 1) (sQ χ g ^ 2) 1
  · exact TraceAgreementReduction.off_W hχ hBig hR hG hρ hρ' hN agr hg hgW
  · rw [agr g hg hgW]

end WeightedShifting

end
end
