import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.Part01
section
open NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CrossFactorNorm
variable {p : ℕ} [Fact p.Prime]

theorem map_xiQ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {q m : ℕ} (qv : Fin q → A) (t : Fin q × Fin m → A)
    (qv' : Fin q → B) (t' : Fin q × Fin m → B) (hq : ∀ i, qv' i = f (qv i)) (ht : ∀ z, t' z = f (t z)) (i : Fin q) :
    f (xiQ qv t i) = xiQ qv' t' i := by
  simp only [xiQ, map_prod, hq, ht]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun s' _ => ?_
  split_ifs <;> simp

theorem crossQ_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {q m : ℕ} (E : ℕ) (qv : Fin q → Aˣ)
    (t : Fin q × Fin m → A) (b2 : Fin q × Fin (m + 1) → A) (qv' : Fin q → Bˣ) (t' : Fin q × Fin m → B)
    (b2' : Fin q × Fin (m + 1) → B) (hq : ∀ i, (qv' i : B) = f (qv i)) (ht : ∀ z, t' z = f (t z))
    (hb : ∀ z, b2' z = f (b2 z)) (i : Fin q) :
    f (crossQ E qv t b2 i) = crossQ E qv' t' b2' i := by
  have hu : qv' i = Units.map (f : A →* B) (qv i) := Units.ext (by simp [hq])
  have hz : ∀ z : ℤ, f ((qv i ^ z : Aˣ) : A) = ((qv' i ^ z : Bˣ) : B) := by
    intro z; rw [hu, ← map_zpow]; rfl
  simp only [crossQ, map_prod, map_sum, map_mul, map_pow, hz, ht, hq, map_neg, map_one]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h <;> simp [hb]

theorem mem_Ol_iff_norm_le₂ (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_coe_Ol_le_one₃ (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := (mem_Ol_iff_norm_le₂ _).1 x.2

theorem mem_Ol_of_mem_OE {E : Cf p} {x : Ql p} (h : x ∈ OE E) : x ∈ Ol p := (mem_Ol_iff_norm_le₂ x).2 (LocalLiftingRing.mem_coefficientRing_iff.1 h).2

theorem norm_p_eq : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends p (p : ℚ_[p]), map_natCast]

theorem norm_p_lt_one : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p_eq]; exact Padic.norm_p_lt_one

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_p_eq]; exact norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem norm_algebraMap_padicInt_le_one₂ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Ql p) a‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p), PadicAlgCl.norm_extends]
  exact a.2

end CrossFactorNorm
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CrossFactorUnit
open CrossFactorNorm
variable {p : ℕ} [Fact p.Prime]

theorem exists_padicInt_unit_eq_natCast_unit (n : ℕ) : ∃ u : ℤ_[p]ˣ, algebraMap ℤ_[p] (Ql p) u =
    (((if h : IsUnit ((n : Ol p)) then h.unit else 1 : (Ol p)ˣ) : Ol p) : Ql p) := by
  split_ifs with h
  · have h1 : ‖(n : Ql p)‖ = 1 := by
      obtain ⟨v, hv⟩ := h
      have a1 := norm_coe_Ol_le_one₃ (v : Ol p)
      have a2 := norm_coe_Ol_le_one₃ ((v⁻¹ : (Ol p)ˣ) : Ol p)
      have e : ((v : Ol p) : Ql p) * (((v⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by
        rw [← Subring.coe_mul, Units.mul_inv]; rfl
      have e2 := congrArg norm e
      rw [norm_mul, norm_one] at e2
      have hvn : ((v : Ol p) : Ql p) = (n : Ql p) := by rw [hv]; simp
      rw [← hvn]
      nlinarith [norm_nonneg ((v : Ol p) : Ql p), norm_nonneg (((v⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)]
    have h2 : ‖(n : ℤ_[p])‖ = 1 := by
      rw [← h1, PadicInt.norm_def, PadicInt.coe_natCast, ← PadicAlgCl.norm_extends p, map_natCast]
    refine ⟨(PadicInt.isUnit_iff.2 h2).unit, ?_⟩
    simp
  · exact ⟨1, by simp⟩

theorem exists_padicInt_unit_eq_qu {F : Fld} [NumberField F] [IsCMField F] (w : Pl F) :
    ∃ u : ℤ_[p]ˣ, algebraMap ℤ_[p] (Ql p) u = ((qu p w : Ol p) : Ql p) := by
  simpa [qu] using exists_padicInt_unit_eq_natCast_unit (p := p) (Ideal.absNorm w.asIdeal)

end CrossFactorUnit
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TruncatedCongruenceDivision
open CrossFactorNorm
variable {p : ℕ} [Fact p.Prime]

theorem quotient_mk_natCast_eq_one {E' : Cf p} {K n : ℕ} (h : ((n : ℕ) : FramedDeformation.Trc E' K) = 1) :
    Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) (n : Ol p) = 1 := by
  have h' : Ideal.Quotient.mk (Ideal.span {(p : OE E') ^ K}) (n : OE E') = Ideal.Quotient.mk _ 1 := by
    rw [map_natCast, map_one]; exact h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h')
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨⟨(a : Ql p), mem_Ol_of_mem_OE a.2⟩, ?_⟩
  apply Subtype.ext
  have := congrArg (fun z : OE E' => (z : Ql p)) ha
  simpa using this

theorem quotient_mk_qu_eq_one {F : Fld} [NumberField F] [IsCMField F] {E' : Cf p} {K : ℕ} (w : Pl F)
    (h : ((Ideal.absNorm w.asIdeal : ℕ) : FramedDeformation.Trc E' K) = 1) :
    Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) ((qu p w : (Ol p)ˣ) : Ol p) = 1 := by
  unfold qu; split_ifs
  · exact quotient_mk_natCast_eq_one h
  · simp

theorem norm_of_cong {K : ℕ} {x y : Ol p}
    (h : Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) x = Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) y) :
    ‖(x : Ql p) - (y : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have e := congrArg (fun z : Ol p => (z : Ql p)) hc
  rw [show (x : Ql p) - (y : Ql p) = ((x - y : Ol p) : Ql p) by simp, ← e]
  rw [show ((c * (p : Ol p) ^ K : Ol p) : Ql p) = (c : Ql p) * (p : Ql p) ^ K by simp, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_coe_Ol_le_one₃ c)

theorem norm_xiQ_mul_crossQ_sub_le {K q m Ew : ℕ} (Nv : Fin q → Ol p) (qv : Fin q → (Ol p)ˣ) (t : Fin q × Fin m → Ol p)
    (b2 : Fin q × Fin (m + 1) → Ol p) (hN : ∀ i, Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) (Nv i) = 1)
    (hq : ∀ i, Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K}) (qv i : Ol p) = 1) (i : Fin q) :
    ‖((xiQ Nv t i * crossQ Ew qv t b2 i : Ol p) : Ql p) -
      ((xiQ (fun _ => (1 : Ol p)) t i * crossQ Ew (fun _ => (1 : (Ol p)ˣ)) t b2 i : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  apply norm_of_cong
  set f := Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})
  rw [map_mul, map_mul, map_xiQ f Nv t (fun _ => 1) (f ∘ t) (fun i => (hN i).symm) (fun _ => rfl),
    map_xiQ f (fun _ => 1) t (fun _ => 1) (f ∘ t) (fun _ => (map_one f).symm) (fun _ => rfl),
    crossQ_map f Ew qv t b2 (fun _ => 1) (f ∘ t) (f ∘ b2) (fun i => by simpa using (hq i).symm) (fun _ => rfl) (fun _ => rfl),
    crossQ_map f Ew (fun _ => 1) t b2 (fun _ => 1) (f ∘ t) (f ∘ b2) (fun _ => by simp) (fun _ => rfl) (fun _ => rfl)]

theorem aeval_mem {σ : Type} (f : σ → Ql p) (hf : ∀ s, f s ∈ Ol p) (Q : MvPolynomial σ ℤ_[p]) : aeval f Q ∈ Ol p := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact (mem_Ol_iff_norm_le₂ _).2 (norm_algebraMap_padicInt_le_one₂ a)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X a s ha => rw [map_mul, aeval_X]; exact mul_mem ha (hf s)

theorem div_step {a1 aN P : Ql p} {K c : ℕ} (hP : ‖P‖ ≤ 1) (hd : ‖aN - a1‖ ≤ ‖(p : Ql p)‖ ^ K)
    (h1 : ‖(p : Ql p)‖ ^ c ≤ ‖a1‖) (h : ‖aN * P‖ ≤ ‖(p : Ql p)‖ ^ K) : ‖P‖ ≤ ‖(p : Ql p)‖ ^ (K - c) := by
  rcases le_or_gt K c with hK | hK
  · rw [Nat.sub_eq_zero_of_le hK, pow_zero]; exact hP
  have hlt : ‖(p : Ql p)‖ ^ K < ‖(p : Ql p)‖ ^ c := pow_lt_pow_right_of_lt_one₀ norm_p_pos norm_p_lt_one hK
  have hN : ‖(p : Ql p)‖ ^ c ≤ ‖aN‖ := by
    by_contra hc
    rw [not_le] at hc
    have h2 := IsUltrametricDist.norm_add_le_max aN (a1 - aN)
    rw [add_sub_cancel] at h2
    have h3 : ‖a1 - aN‖ ≤ ‖(p : Ql p)‖ ^ K := by rw [norm_sub_rev]; exact hd
    have h4 : ‖a1‖ < ‖(p : Ql p)‖ ^ c := lt_of_le_of_lt h2 (max_lt hc (lt_of_le_of_lt h3 hlt))
    linarith
  have hpc : 0 < ‖(p : Ql p)‖ ^ c := pow_pos norm_p_pos c
  rw [norm_mul] at h
  have e : ‖(p : Ql p)‖ ^ K = ‖(p : Ql p)‖ ^ c * ‖(p : Ql p)‖ ^ (K - c) := by
    rw [← pow_add]; congr 1; omega
  rw [e] at h
  exact le_of_mul_le_mul_left (le_trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)) h) hpc

end TruncatedCongruenceDivision
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProductPolynomialEvaluation
open CrossFactorNorm
variable {p : ℕ} [Fact p.Prime]

def GenericProductPolynomial {G0 : Type} {q m : ℕ} (Ew : ℕ) (Nn : Fin q → ℕ) (uZ : Fin q → ℤ_[p]ˣ) (i : Fin q)
    (Q : MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]) :
    MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p] :=
  xiQ (fun i => C ((Nn i : ℕ) : ℤ_[p])) (fun z => X (Sum.inr (Sum.inr (Sum.inl z)))) i *
    crossQ Ew (fun i => Units.map (C : ℤ_[p] →+* MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]).toMonoidHom (uZ i))
      (fun z => X (Sum.inr (Sum.inr (Sum.inl z)))) (fun z => X (Sum.inr (Sum.inr (Sum.inr z)))) i * Q

theorem aeval_generic_polynomial_eq {G0 : Type} {q m : ℕ} (Ew : ℕ) (Nn : Fin q → ℕ) (uZ : Fin q → ℤ_[p]ˣ) (qQ : Fin q → (Ql p)ˣ)
    (hq : ∀ i, (qQ i : Ql p) = algebraMap ℤ_[p] (Ql p) (uZ i)) (i : Fin q)
    (f : G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1)) → Ql p)
    (Q : MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]) :
    aeval f (GenericProductPolynomial Ew Nn uZ i Q) = xiQ (fun i => (Nn i : Ql p)) (fun z => f (Sum.inr (Sum.inr (Sum.inl z)))) i *
      crossQ Ew qQ (fun z => f (Sum.inr (Sum.inr (Sum.inl z)))) (fun z => f (Sum.inr (Sum.inr (Sum.inr z)))) i *
      aeval f Q := by
  have e1 := map_xiQ (aeval f).toRingHom (fun i => (C ((Nn i : ℕ) : ℤ_[p]) :
      MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]))
    (fun z => X (Sum.inr (Sum.inr (Sum.inl z)))) (fun i => (Nn i : Ql p)) (fun z => f (Sum.inr (Sum.inr (Sum.inl z))))
    (fun i => by simp) (fun z => by simp) i
  have e2 := crossQ_map (aeval f).toRingHom Ew
    (fun i => Units.map (C : ℤ_[p] →+* MvPolynomial (G0 ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]).toMonoidHom (uZ i))
    (fun z => X (Sum.inr (Sum.inr (Sum.inl z)))) (fun z => X (Sum.inr (Sum.inr (Sum.inr z)))) qQ
    (fun z => f (Sum.inr (Sum.inr (Sum.inl z)))) (fun z => f (Sum.inr (Sum.inr (Sum.inr z))))
    (fun i => by simp [hq]) (fun z => by simp) (fun z => by simp) i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
  rw [GenericProductPolynomial, map_mul, map_mul, e1, e2]

end ProductPolynomialEvaluation
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open CrossFactorNorm

theorem genT_holds : NRCRkSt.GenT := by
  intro hT p _ m cΞ a hm F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9
    H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i Q hQ u hu
  choose uZ huZ using fun i => CrossFactorUnit.exists_padicInt_unit_eq_qu (p := p) (w i)
  let qQ : Fin q → (Ql p)ˣ := fun i => Units.map (Ol p).subtype.toMonoidHom (qu p (w i))
  have hqQ : ∀ i, (qQ i : Ql p) = algebraMap ℤ_[p] (Ql p) (uZ i) := fun i => by rw [huZ i]; rfl
  have hTr := hT p m F ι E₀ χ S q Ew w φ τ K E E' hE x J Xq j ρ ρ₂ κ t δ b2 hm H1 H2 H3 H4
    (fun i => ⟨(H7 i).1, (H7 i).2.2.2.2⟩) H8 H9 H10 H11 H13 H14 H15 H16
    (ProductPolynomialEvaluation.GenericProductPolynomial Ew (fun i => Ideal.absNorm (w i).asIdeal) uZ i Q) ?_ u hu
  · let tO : Fin q × Fin m → Ol p := fun z => ⟨((t z : OE E') : Ql p), mem_Ol_of_mem_OE (t z).2⟩
    let bO : Fin q × Fin (m + 1) → Ol p := fun z => ⟨((b2 z : OE E') : Ql p), mem_Ol_of_mem_OE (b2 z).2⟩
    have hcong := TruncatedCongruenceDivision.norm_xiQ_mul_crossQ_sub_le (K := K) (Ew := Ew) (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p))
      (fun i => qu p (w i)) tO bO (fun i => TruncatedCongruenceDivision.quotient_mk_natCast_eq_one (H7 i).2.2.2.2)
      (fun i => TruncatedCongruenceDivision.quotient_mk_qu_eq_one (w i) (H7 i).2.2.2.2) i
    have e1 := CrossFactorNorm.map_xiQ (Ol p).subtype (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) tO
      (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ql p)) (fun z => ((t z : OE E') : Ql p)) (fun i => by simp)
      (fun z => rfl) i
    have e2 := CrossFactorNorm.crossQ_map (Ol p).subtype Ew (fun i => qu p (w i)) tO bO qQ (fun z => ((t z : OE E') : Ql p))
      (fun z => ((b2 z : OE E') : Ql p)) (fun i => rfl) (fun z => rfl) (fun z => rfl) i
    have f1 := CrossFactorNorm.map_xiQ (Ol p).subtype (fun _ => (1 : Ol p)) tO (fun _ => (1 : Ql p))
      (fun z => ((t z : OE E') : Ql p)) (fun i => by simp) (fun z => rfl) i
    have f2 := CrossFactorNorm.crossQ_map (Ol p).subtype Ew (fun _ => (1 : (Ol p)ˣ)) tO bO (fun _ => (1 : (Ql p)ˣ))
      (fun z => ((t z : OE E') : Ql p)) (fun z => ((b2 z : OE E') : Ql p)) (fun i => by simp) (fun z => rfl)
      (fun z => rfl) i
    have g1 := CrossFactorNorm.map_xiQ (OE E').subtype (fun _ => (1 : OE E')) t (fun _ => (1 : Ql p))
      (fun z => ((t z : OE E') : Ql p)) (fun i => by simp) (fun z => rfl) i
    have g2 := CrossFactorNorm.crossQ_map (OE E').subtype Ew (fun _ => (1 : (OE E')ˣ)) t b2 (fun _ => (1 : (Ql p)ˣ))
      (fun z => ((t z : OE E') : Ql p)) (fun z => ((b2 z : OE E') : Ql p)) (fun i => by simp) (fun z => rfl)
      (fun z => rfl) i
    have hN : ((xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) tO i * crossQ Ew (fun i => qu p (w i)) tO bO i :
        Ol p) : Ql p) = xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ql p)) (fun z => ((t z : OE E') : Ql p)) i *
        crossQ Ew qQ (fun z => ((t z : OE E') : Ql p)) (fun z => ((b2 z : OE E') : Ql p)) i := by
      show (Ol p).subtype (_ * _) = _
      rw [map_mul, e1, e2]
    have h1 : ((xiQ (fun _ => (1 : Ol p)) tO i * crossQ Ew (fun _ => (1 : (Ol p)ˣ)) tO bO i : Ol p) : Ql p) =
        xiQ (fun _ => (1 : Ql p)) (fun z => ((t z : OE E') : Ql p)) i * crossQ Ew (fun _ => (1 : (Ql p)ˣ)) (fun z => ((t z : OE E') : Ql p)) (fun z => ((b2 z : OE E') : Ql p)) i := by
      show (Ol p).subtype (_ * _) = _
      rw [map_mul, f1, f2]
    have k1 : ((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : Ql p) =
        xiQ (fun _ => (1 : Ql p)) (fun z => ((t z : OE E') : Ql p)) i * crossQ Ew (fun _ => (1 : (Ql p)ˣ)) (fun z => ((t z : OE E') : Ql p)) (fun z => ((b2 z : OE E') : Ql p)) i := by
      show (OE E').subtype (_ * _) = _
      rw [map_mul, g1, g2]
    rw [hN, h1] at hcong
    have hX1 := H17 i
    rw [k1] at hX1
    have hP := TruncatedCongruenceDivision.aeval_mem (Sum.elim (fun g => ((u g : OE E') : Ql p)) (Sum.elim (fun z => ((δ z : OE E') : Ql p))
      (Sum.elim (fun z => ((t z : OE E') : Ql p)) fun z => ((b2 z : OE E') : Ql p))))
      (fun s => by rcases s with g | z | z | z <;> simp <;> exact mem_Ol_of_mem_OE (Subtype.property _)) Q
    rw [ProductPolynomialEvaluation.aeval_generic_polynomial_eq Ew _ uZ qQ hqQ i] at hTr
    simp only [Sum.elim_inl, Sum.elim_inr] at hTr
    unfold WeightedShifting.Cg at hTr ⊢
    rw [sub_zero] at hTr ⊢
    exact TruncatedCongruenceDivision.div_step ((mem_Ol_iff_norm_le₂ _).1 hP) hcong hX1 hTr
  · intro y
    rw [ProductPolynomialEvaluation.aeval_generic_polynomial_eq Ew _ uZ qQ hqQ i]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have ex := CrossFactorNorm.map_xiQ (Ol p).subtype (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t
      (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ql p)) (fun z => (((Xq y).t z : Ol p) : Ql p)) (fun i => by simp)
      (fun z => rfl) i
    have ec := CrossFactorNorm.crossQ_map (Ol p).subtype Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 qQ
      (fun z => (((Xq y).t z : Ol p) : Ql p)) (fun z => (((Xq y).b2 z : Ol p) : Ql p)) (fun i => rfl) (fun z => rfl)
      (fun z => rfl) i
    rw [← ex, ← ec]
    by_cases hx : xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t i = 0
    · rw [hx]; simp
    by_cases hc : crossQ Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 i = 0
    · rw [hc]; simp
    rw [hQ y hx hc, mul_zero]

end AutomorphicCohomology

end
end
