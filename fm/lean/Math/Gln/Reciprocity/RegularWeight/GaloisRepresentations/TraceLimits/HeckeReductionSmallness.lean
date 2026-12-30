import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelSatakeProduct
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.DivisibilityFromNorms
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
namespace HeckeReductionSmallness
open IntegerNormCongruence TwistCharacterDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem small_mk {E' : Cf p} {K : ℕ} (o : OE E') (h : NormFunctor.mkT E' K o = 0) : Cg p K o 0 := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨a, rfl⟩ := h
  unfold Cg
  rw [sub_zero]
  have ha : ‖((a : OE E') : Ql p)‖ ≤ 1 := UnitarySimilitudeShimura.Cl.mem_Ol.1 (Subring.mem_inf.1 a.2).2
  have e : (((a * (p : OE E') ^ K : OE E')) : Ql p) = (a : Ql p) * (p : Ql p) ^ K := by push_cast; rfl
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ha

theorem cg_of_mk {E' : Cf p} {K : ℕ} (o o' : OE E') (h : NormFunctor.mkT E' K o = NormFunctor.mkT E' K o') : Cg p K o o' := by
  have := small_mk (o - o') (by rw [map_sub, h, sub_self])
  unfold Cg at this ⊢
  simpa using this

theorem sqm_eq_one_of_norm_sq_sub_one_le {c : ℕ} {χ : G →* ℤ_[p]ˣ} {g : G}
    (h : ‖sQ χ g ^ 2 - 1‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) : TraceLimitStatements.sqm p c χ g = 1 := by
  have e : sQ χ g ^ 2 - 1 = algebraMap ℚ_[p] (Ql p) ((((χ g : ℤ_[p]) ^ 2 - 1 : ℤ_[p])) : ℚ_[p]) := by
    simp [sQ]
  rw [e, PadicAlgCl.norm_extends, norm_p_eq, Padic.norm_p] at h
  have hy : ‖((χ g : ℤ_[p]) ^ 2 - 1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_def, zpow_neg, zpow_natCast, ← inv_pow]; exact h
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 hy
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero] at hmem
  ext
  simp [TraceLimitStatements.sqm, hmem]

theorem not_dvd_of {c q : ℕ} {χ : G →* ℤ_[p]ˣ} {φ g : G} (hq : sQ χ φ * q = 1)
    (hc : Cg p (c + 1) (sQ χ (φ * g)) 1) (hs : TraceLimitStatements.sqm p c χ g ≠ 1) : ¬ p ^ (c + 1) ∣ q ^ 2 - 1 := by
  intro hd
  apply hs
  apply sqm_eq_one_of_norm_sq_sub_one_le
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
  have e1 : (((q ^ 2 - 1 : ℕ) : ℕ) : Ql p) = (q : Ql p) ^ 2 - 1 := by push_cast [hq1]; ring
  have A := norm_of_dvd (p := p) hd
  rw [e1] at A
  set u := sQ χ φ
  set v := sQ χ g
  have hv : ‖v‖ ≤ 1 := norm_sQ_le _ _
  have hdiff : v - q = q * (u * v - 1) := by linear_combination (-v) * hq
  have B : ‖v - q‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := by
    unfold Cg at hc
    rw [sQ_mul] at hc
    rw [hdiff, norm_mul]
    calc ‖(q : Ql p)‖ * ‖u * v - 1‖ ≤ 1 * ‖(p : Ql p)‖ ^ (c + 1) :=
          mul_le_mul (norm_nat_le q) hc (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have e2 : v ^ 2 - 1 = (v - q) * (v + q) + ((q : Ql p) ^ 2 - 1) := by ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ A)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans B
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv (norm_nat_le q))

theorem cls_eq_zero (hL : LosUniformVanishing) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (d : UltraproductAlgebraicClosure p U) (hd : ∀ K : ℕ, ∃ f : ℕ → Ol p, ultraproductClass U f = d ∧
      ∀ᶠ n in (U : Filter ℕ), ‖((f n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) : d = 0 := by
  obtain ⟨⟨ψ, hψ⟩, hker, -, -⟩ := hL p U hU
  obtain ⟨f0, hf0, -⟩ := hd 0
  rw [← hf0, hker]
  intro k
  obtain ⟨fk, hfk, hsk⟩ := hd k
  have h0 : ultraproductClass U (f0 - fk) = 0 := by rw [← hψ, map_sub, hψ, hψ, hf0, hfk, sub_self]
  have h2 := (hker _).1 h0 k
  filter_upwards [h2, hsk] with n h1 h3
  have e : ((f0 n : Ol p) : Ql p) = (((f0 - fk) n : Ol p) : Ql p) + ((fk n : Ol p) : Ql p) := by
    simp
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h3)

end HeckeReductionSmallness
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
namespace TraceCloseness
open IntegerNormCongruence TwistCharacterDivisibility GenericTraceApproximation HeckeReductionSmallness
variable {p : ℕ} [Fact p.Prime]

theorem trace_close {m K : ℕ} {X Y : Matrix (Fin m) (Fin m) (Ql p)} (h : ∀ i i', Cg p K (X i i') (Y i i')) :
    Cg p K X.trace Y.trace := by
  unfold Cg at *
  rw [← Matrix.trace_sub]
  unfold Matrix.trace
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by simpa using h i i

theorem cg_mono {K K' : ℕ} (h : K ≤ K') {x y : Ql p} (hc : Cg p K' x y) : Cg p K x y := by
  unfold Cg at *
  exact hc.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one.le h)

theorem sQ_inv_mul {χ : G →* ℤ_[p]ˣ} {φ : G} {q : ℕ} (h : sQ χ φ⁻¹ = q) : sQ χ φ * q = 1 := by
  rw [← h, ← sQ_mul, mul_inv_cancel, sQ_one]

end TraceCloseness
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
namespace TraceApproximationStep
open IntegerNormCongruence TwistCharacterDivisibility GenericTraceApproximation HeckeReductionSmallness TraceCloseness

theorem step {a b : ℕ} {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {E₀ : Fld} {c : ℕ}
    {S : ℕ → Finset (Pl F)} {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime] {E E' : Cf p} {Kn K' : ℕ → ℕ}
    (hK : ∀ n, K' n ≤ Kn n) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n))
    (ρ : (ℕ → G) → Matrix (Fin (a + b)) (Fin (a + b)) (Ql p)) {χ : G →* ℤ_[p]ˣ} {a' b' : ℕ}
    (A₁ : (ℕ → Gal F) →* Matrix (Fin a') (Fin a') (UltraproductAlgebraicClosure p U)) (A₂ : (ℕ → Gal F) →* Matrix (Fin b') (Fin b') (UltraproductAlgebraicClosure p U))
    (N M : ℕ → Fld) (γ : ℕ → Gal F) (hMf : ∀ n, FiniteDimensional ℚ (M n))
    (hFA : FrobAp) (hB : UnitarySimilitudeShimura.Base F E₀) (hχ : IsCyc F χ) (hS : ∀ n, UnitaryTraceFormula.ovP F p ⊆ S n)
    (hT : Filter.Tendsto K' (U : Filter ℕ) Filter.atTop) (hNf : ∀ n, FiniteDimensional ℚ (N n))
    (hNA : ∀ δ : ℕ → Gal F, (∀ n, (δ n : G) ∈ Gal (N n)) → A₁ δ = 1 ∧ A₂ δ = 1)
    (htr : ∀ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (o : ∀ n, OE E'), (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧
      TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n) ∧ NormFunctor.mkT E' (K' n) (o n) = xv ((truncationReduction₂ E' (hK n)).comp (x n)) (w n) true 1) →
      (A₁ φ⁻¹).trace + (A₂ φ⁻¹).trace = ultraproductClass U fun n => integersInclusion E' (o n))
    (hsq : ∀ n, TraceLimitStatements.sqm p c χ (γ n) ≠ 1) :
    ∃ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G) (o : ∀ n, OE E'),
      (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) ∧
      (∀ n, NormFunctor.mkT E' (K' n) (o n) = xv ((truncationReduction₂ E' (hK n)).comp (x n)) (w n) true 1) ∧
      (∀ n, φ n * (γ n : G) ∈ Gal (M n)) ∧ (A₁ γ).trace + (A₂ γ).trace = (ultraproductClass U fun n => integersInclusion E' (o n)) := by
  obtain ⟨Mχ, fχ, hMχ⟩ := hχ.lc (c + 1)
  have hex : ∀ n, ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S n ∧ cP w ∉ S n ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
      UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ φ * (γ n : G) ∈ Gal (N n ⊔ M n ⊔ Mχ) := fun n => by
    have := hNf n; have := hMf n; have := fχ
    exact hFA F E₀ _ (S n) (γ n) hB inferInstance (γ n).2
  choose w P φ hwS hcS hc hsp hsp' hov hfr hφγ using hex
  have hWc : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) := fun n => by
    have hpw : (p : 𝓞 F) ∉ (w n).asIdeal := fun h => hwS n (hS n h)
    refine ⟨hwS n, hc n, hsp n, not_dvd_of (sQ_inv_mul (sQ_frob hχ hpw (hov n) (hfr n))) (hMχ _ (gal_sup_right _ _ (hφγ n)))
      (hsq n)⟩
  have ho : ∀ n, ∃ o : OE E', NormFunctor.mkT E' (K' n) o = xv ((truncationReduction₂ E' (hK n)).comp (x n)) (w n) true 1 := fun n => by
    unfold NormFunctor.mkT; exact Ideal.Quotient.mk_surjective _
  choose o ho using ho
  let φs : ℕ → Gal F := fun n => ⟨φ n, (hfr n).1⟩
  have ht := htr w P φs o fun n => ⟨hWc n, hov n, hfr n, ho n⟩
  refine ⟨w, hWc, P, φ, o, fun n => ⟨hov n, hfr n⟩, ho, fun n => gal_sup_right _ _ (gal_sup_left _ _ (hφγ n)), ?_⟩
  obtain ⟨h1, h2⟩ := hNA (φs * γ) fun n => gal_sup_left _ _ (gal_sup_left _ _ (hφγ n))
  have e : γ = φs⁻¹ * (φs * γ) := by group
  rw [e, map_mul A₁ φs⁻¹ (φs * γ), map_mul A₂ φs⁻¹ (φs * γ), h1, h2, mul_one, mul_one, ht]

end TraceApproximationStep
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
namespace CharpolyCloseness
open IntegerNormCongruence HeckeReductionSmallness

theorem mk_close {m : ℕ} {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
    {E E' : Cf p} {K K' : ℕ} (h : K' ≤ K) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) {w : Pl F}
    (hw1 : w ∉ S) (hw2 : cP w ≠ w) (hm : 1 ≤ m) (i : Fin (m + 1)) (hi : (i : ℕ) = 1) {o o' : OE E'}
    (hmk : Ideal.Quotient.mk _ o' = x (MvPolynomial.X (⟨w, hw1, hw2⟩, i, true)))
    (ho : NormFunctor.mkT E' K' o = xv ((truncationReduction₂ E' h).comp x) w true 1) : Cg p K' o o' := by
  apply cg_of_mk
  rw [ho]
  have e : (⟨1, by omega⟩ : Fin (m + 1)) = i := Fin.ext hi.symm
  simp only [xv, if_neg one_ne_zero, dif_pos (⟨hw1, hw2, hm⟩ : w ∉ S ∧ cP w ≠ w ∧ 1 ≤ m), RingHom.comp_apply]
  rw [e, ← hmk]
  rfl

theorem congruent_trace_of_charpoly_coeff_close {m K : ℕ} {p : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (q : ℕ) (i : Fin (m + 1)) (hi : (i : ℕ) = 1)
    (Y : Matrix (Fin m) (Fin m) (Ql p)) (y : Ql p)
    (h : ‖(q : Ql p) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * y - (-1) ^ (i : ℕ) * Y.charpoly.coeff (m - i)‖ ≤
      ‖(p : Ql p)‖ ^ K) : Cg p K y Y.trace := by
  rw [hi] at h
  unfold Cg
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
  convert h using 2
  simp

end CharpolyCloseness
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
open IntegerNormCongruence HeckeReductionSmallness TraceCloseness TraceApproximationStep CharpolyCloseness

theorem core_holds : TraceLimitStatements.Core := by
  intro a b F _ _ p _ E₀ c S U _ E E' Kn K' hK x ρ χ a' b' A₁ A₂ N ι' γ hFA hL hB hχ hS hU hT hNf hNA htr hι hmul hρ
    hcp hsq
  set t := (ρ fun n => ((γ n : Gal F) : G)).trace with ht
  have hst : ∀ K : ℕ, ∃ f : ℕ → Ol p, ultraproductClass U f = (A₁ γ).trace + (A₂ γ).trace ∧
      ∀ᶠ n in (U : Filter ℕ), Cg p K ((f n : Ol p) : Ql p) t := by
    intro K
    obtain ⟨ρn, M, hMf, hM, hap⟩ := hρ K
    obtain ⟨w, hw, P, φ, o, hOF, ho, hφM, hLt⟩ := step hK x ρ A₁ A₂ N M γ hMf hFA hB hχ hS hT hNf hNA htr hsq
    refine ⟨fun n => integersInclusion E' (o n), hLt.symm, ?_⟩
    have hφF : ∀ n, (φ n)⁻¹ ∈ Gal F := fun n => inv_mem (hOF n).2.1
    have hT' : ∀ᶠ n in (U : Filter ℕ), K ≤ K' n := Filter.tendsto_atTop.1 hT K
    rcases Nat.eq_zero_or_pos (a + b) with hab | hab
    · filter_upwards [hT'] with n hn
      have hx0 : xv ((truncationReduction₂ E' (hK n)).comp (x n)) (w n) true 1 = 0 := by
        simp only [xv, if_neg one_ne_zero]
        rw [dif_neg (by omega)]
      have h0 := small_mk (o n) (by rw [ho n, hx0])
      have : IsEmpty (Fin (a + b)) := by rw [hab]; infer_instance
      have t0 : t = 0 := by simp [ht, Matrix.trace]
      rw [t0]
      exact cg_mono hn h0
    · filter_upwards [hT', hcp w hw P φ hOF ⟨1, by omega⟩ Nat.one_pos K, hap (fun n => (φ n)⁻¹) hφF,
        hap (fun n => ((γ n : Gal F) : G)) (fun n => (γ n).2), hM] with n hn hc hφ hγ hMn
      obtain ⟨o', hmk, hno⟩ := hc
      have c1 : Cg p (K' n) (o n) o' := mk_close (hK n) (x n) (hw n).1 (hw n).2.1 hab _ rfl hmk (ho n)
      have c2 : Cg p K o' (ρ fun n => (φ n)⁻¹).trace := 
        congruent_trace_of_charpoly_coeff_close hab (Ideal.absNorm (w n).asIdeal) ⟨1, by omega⟩ rfl (ρ fun n => (φ n)⁻¹) (o' : Ql p) hno
      have c3 : Cg p K (ρ fun n => (φ n)⁻¹).trace t := trace_close fun i i' =>
        cg_trans (cg_symm (hφ i i')) (cg_trans (hMn _ (hφF n) _ (γ n).2 (by rw [inv_inv]; exact hφM n) i i') (hγ i i'))
      exact cg_trans (cg_mono hn c1) (cg_trans c2 c3)
  obtain ⟨f0, -, hf0⟩ := hst 0
  obtain ⟨n0, hn0⟩ := hf0.exists
  have ht1 : ‖t‖ ≤ 1 := by
    have e : t = (t - ((f0 n0 : Ol p) : Ql p)) + ((f0 n0 : Ol p) : Ql p) := by ring
    unfold Cg at hn0
    rw [pow_zero, ← norm_neg, neg_sub] at hn0
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn0 (norm_coe_padicClosureIntegers_le_one _))
  let t0 : Ol p := ⟨t, (mem_closureIntegers_iff_norm_le_one _).2 ht1⟩
  obtain ⟨⟨ψ, hψ⟩, -, -, -⟩ := hL p U hU
  rw [← sub_eq_zero, show ι' t = ultraproductClass U fun _ => t0 from hι t0]
  apply cls_eq_zero hL U hU
  intro K
  obtain ⟨f, hf, hev⟩ := hst K
  refine ⟨f - fun _ => t0, by rw [← hψ, map_sub, hψ, hψ, hf], ?_⟩
  filter_upwards [hev] with n hn
  simpa [Cg, t0] using hn

end WeightedShifting

end
end
