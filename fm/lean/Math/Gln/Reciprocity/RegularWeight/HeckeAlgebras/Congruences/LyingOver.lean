import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.MonicFactorIntegrality
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PadicNormDivisibility

variable {p : ℕ} [Fact p.Prime]

lemma norm_pQl : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']

lemma norm_pQl_lt : ‖(p : Ql p)‖ < 1 := by
  rw [norm_pQl]; exact Padic.norm_p_lt_one

lemma norm_pQl_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_pQl, Padic.norm_p]; exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

lemma dvd_of_norm {x y : Ol p} (hy : y ≠ 0) (h : ‖(x : Ql p)‖ ≤ ‖(y : Ql p)‖) : y ∣ x := by
  have hy' : (y : Ql p) ≠ 0 := fun e => hy (Subtype.ext e)
  have hm : (x : Ql p) / y ∈ Ol p := by
    apply UnitarySimilitudeShimura.Cl.mem_Ol.2
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  change (x : Ql p) = (y : Ql p) * ((x : Ql p) / y)
  field_simp

lemma dvd_pow (d : Ol p) (hd : d ≠ 0) : ∃ c : ℕ, d ∣ (p : Ol p) ^ c := by
  have hd' : 0 < ‖(d : Ql p)‖ := norm_pos_iff.2 fun e => hd (Subtype.ext e)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hd' (norm_pQl_lt (p := p))
  refine ⟨c, dvd_of_norm hd ?_⟩
  have : (((p : Ol p) ^ c : Ol p) : Ql p) = (p : Ql p) ^ c := by push_cast; rfl
  rw [this, norm_pow]; exact hc.le

end PadicNormDivisibility
end WeightedShifting
end
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SeparatingPolynomials

variable {p : ℕ} [Fact p.Prime]

def separatingVariable {σ R : Type} {b b' : σ → R} (h : ¬ b = b') : σ := (Function.ne_iff.1 h).choose

lemma apply_separatingVariable_ne {σ R : Type} {b b' : σ → R} (h : ¬ b = b') : b (separatingVariable h) ≠ b' (separatingVariable h) :=
  (Function.ne_iff.1 h).choose_spec

def separatingPolynomial {σ R : Type} [CommRing R] (Z : Finset (σ → R)) (b : σ → R) : MvPolynomial σ R :=
  ∏ b' ∈ Z.erase b, if h : b = b' then 1 else (X (separatingVariable h) - C (b' (separatingVariable h)))

lemma eval_separatingPolynomial_ne_zero {σ R : Type} [CommRing R] [IsDomain R] (Z : Finset (σ → R)) (b : σ → R) :
    eval b (separatingPolynomial Z b) ≠ 0 := by
  unfold separatingPolynomial
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro b' hb'
  have h : ¬ b = b' := (Finset.ne_of_mem_erase hb').symm
  rw [dif_neg h]
  simp only [map_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (apply_separatingVariable_ne h)

lemma eval_separatingPolynomial_eq_zero {σ R : Type} [CommRing R] (Z : Finset (σ → R)) {b b' : σ → R} (hb' : b' ∈ Z)
    (h : b' ≠ b) : eval b' (separatingPolynomial Z b) = 0 := by
  unfold separatingPolynomial
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, hb'⟩) ?_
  rw [dif_neg (Ne.symm h)]
  simp

theorem lift {σ J : Type} [Fintype J] (b : J → σ → Ol p) : ∃ c : ℕ, ∀ (k : ℕ) (x : MvPolynomial σ (Ol p)),
    (∀ j, (p : Ol p) ^ (k + c) ∣ eval (b j) x) →
    x ∈ (⨅ j, RingHom.ker (eval (b j))) ⊔ Ideal.span {(p : MvPolynomial σ (Ol p)) ^ k} := by
  set Z : Finset (σ → Ol p) := Finset.univ.image b
  set D : Ol p := ∏ b' ∈ Z, eval b' (separatingPolynomial Z b')
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun b' _ => eval_separatingPolynomial_ne_zero Z b'
  obtain ⟨c, hc⟩ := PadicNormDivisibility.dvd_pow D hD
  refine ⟨c, fun k x hx => ?_⟩
  have key : ∀ b', ∃ α : Ol p, b' ∈ Z → eval b' x = (p : Ol p) ^ k * (eval b' (separatingPolynomial Z b') * α) := by
    intro b'
    by_cases hb : b' ∈ Z
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨z, hz⟩ := hx j
      obtain ⟨e, he⟩ := (Finset.dvd_prod_of_mem _ hb).trans hc
      exact ⟨z * e, fun _ => by rw [hz, pow_add, he]; ring⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose α hα using key
  set y : MvPolynomial σ (Ol p) := ∑ b' ∈ Z, C (α b') * separatingPolynomial Z b'
  have hy : ∀ b' ∈ Z, eval b' y = eval b' (separatingPolynomial Z b') * α b' := by
    intro b' hb'
    simp only [y, map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single b']
    · ring
    · intro b'' _ hne; rw [eval_separatingPolynomial_eq_zero Z hb' (Ne.symm hne), mul_zero]
    · intro h; exact absurd hb' h
  have e : x = (x - (p : MvPolynomial σ (Ol p)) ^ k * y) + (p : MvPolynomial σ (Ol p)) ^ k * y := by ring
  rw [e]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [Ideal.mem_iInf]
  intro j
  have hb : b j ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, hy _ hb, hα _ hb, sub_self]

end SeparatingPolynomials
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GaloisRepTrivialModPrimePower

variable {p : ℕ} [Fact p.Prime]

lemma p_ne_zero : (p : Ol p) ≠ 0 := by
  intro e
  have := congrArg (fun x : Ol p => (x : Ql p)) e
  simp only [ZeroMemClass.coe_zero] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

lemma rep_one {N : ℕ} {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsHom H r) : r 1 = 1 := by
  have h := hr 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact h.symm)

theorem exM {N : ℕ} {J : Type} [Fintype J] (F : Fld) (r : J → Rep N (Ol p)) (hr : ∀ j, IsRep (Gal F) (r j)) (K : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal F, h ∈ Gal M → ∀ j a b,
      (p : Ol p) ^ K ∣ ((r j h).val a b - (1 : Matrix (Fin N) (Fin N) (Ol p)) a b) := by
  set f : G → J → Matrix (Fin N) (Fin N) (Ql p) := fun g j => (AutomorphyLiftingStatement.gen (r j) g).val with hfdef
  have hc : ContinuousOn f (Gal F : Set G) := continuousOn_pi.2 fun j => (hr j).2
  have hf1 : f 1 = fun j => 1 := by
    funext j; simp [f, AutomorphyLiftingStatement.gen, rep_one (hr j).1]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  set ε : ℝ := ‖(p : Ql p)‖ ^ K
  have hε : 0 < ε := pow_pos PadicNormDivisibility.norm_pQl_pos K
  have hnh : {x : J → Matrix (Fin N) (Fin N) (Ql p) | ∀ j a b, ‖x j a b - (1 : Matrix (Fin N) (Fin N) (Ql p)) a b‖ < ε}
      ∈ nhds (f 1) := by
    rw [hf1]
    show ∀ᶠ x in nhds (fun _ : J => (1 : Matrix (Fin N) (Fin N) (Ql p))), ∀ j a b, _
    refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have hcont : Continuous fun x : J → Matrix (Fin N) (Fin N) (Ql p) => x j a b := (continuous_apply j).matrix_elem a b
    exact ((hcont.tendsto _).eventually (Metric.ball_mem_nhds _ hε)).mono fun x hx => by
      simpa [dist_eq_norm] using hx
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 (hc 1 (one_mem _) hnh)
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨E, hE, fun h hF hM j a b => ?_⟩
  have hlt := hsub ⟨hEu hM, hF⟩ j a b
  refine PadicNormDivisibility.dvd_of_norm (pow_ne_zero _ p_ne_zero) ?_
  have e1 : (((r j h).val a b - (1 : Matrix (Fin N) (Fin N) (Ol p)) a b : Ol p) : Ql p) =
      f h j a b - (1 : Matrix (Fin N) (Fin N) (Ql p)) a b := by
    simp only [f, AutomorphyLiftingStatement.gen, Matrix.one_apply]
    split_ifs <;> simp
  have e2 : (((p : Ol p) ^ K : Ol p) : Ql p) = (p : Ql p) ^ K := by push_cast; rfl
  rw [e1, e2, norm_pow]
  exact hlt.le

end GaloisRepTrivialModPrimePower
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TraceCongruenceModPrimePower

variable {p : ℕ} [Fact p.Prime]

lemma ring_aeval {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {I : Type} (t : I → A)
    (Q : MvPolynomial I ℤ) : f (aeval t Q) = aeval (f ∘ t) Q := by
  simp only [MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

lemma dvd_aeval {I : Type} (K : ℕ) (β t : I → Ol p) (h : ∀ i, (p : Ol p) ^ K ∣ β i - t i) (Q : MvPolynomial I ℤ)
    (h0 : aeval t Q = 0) : (p : Ol p) ^ K ∣ aeval β Q := by
  set q := Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})
  have e : q ∘ β = q ∘ t := funext fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i))
  have : q (aeval β Q) = 0 := by rw [ring_aeval, e, ← ring_aeval, h0, map_zero]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)

lemma trace_gen {N : ℕ} (r : Rep N (Ol p)) (g : G) :
    (AutomorphyLiftingStatement.gen r g).val.trace = (((r g).val.trace : Ol p) : Ql p) := by
  simp [AutomorphyLiftingStatement.gen, Matrix.trace, Matrix.map_apply]

lemma cong_tr {N K : ℕ} {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsHom H r) {φ h : G} (hφ : φ ∈ H) (hh : h ∈ H)
    (hc : ∀ a b, (p : Ol p) ^ K ∣ ((r h).val a b - (1 : Matrix (Fin N) (Fin N) (Ol p)) a b)) :
    (p : Ol p) ^ K ∣ (r φ).val.trace - (r (φ * h)).val.trace := by
  rw [hr φ hφ h hh, Units.val_mul]
  have : (r φ).val.trace - ((r φ).val * (r h).val).trace = -((r φ).val * ((r h).val - 1)).trace := by
    rw [mul_sub, mul_one, Matrix.trace_sub]; ring
  rw [this, dvd_neg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
  exact Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => Dvd.dvd.mul_left (hc b a) _

end TraceCongruenceModPrimePower
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace EigensystemApproximation

theorem galoisValueApproximation_proof : GaloisValueApproximation := by
  intro N F _ _ p _ ι E₀ S J _ Y k hN
  obtain ⟨c, hc⟩ := SeparatingPolynomials.lift (p := p) (fun j => (Y j).b)
  obtain ⟨M, hM, hMr⟩ := GaloisRepTrivialModPrimePower.exM (p := p) F (fun j => (Y j).r) (fun j => (Y j).at'.1) (k + c)
  refine ⟨M, hM, fun I g w P φ Q hi hQ => ?_⟩
  refine hc k (aeval (fun i => tu p N S (w i) 1) Q) fun j => ?_
  have hw : ∀ i, w i ∉ S ∧ cP (w i) ≠ w i := fun i => ⟨(hi i).2.1, (hi i).2.2.1⟩
  set β : I → Ol p := fun i => (Y j).b (⟨w i, (hw i).1, (hw i).2⟩, ⟨1, by omega⟩) with hβ
  have htu : ∀ i, eval (Y j).b (tu p N S (w i) 1) = β i := by
    intro i
    simp only [tu, β]
    rw [if_neg one_ne_zero, dif_pos ⟨(hw i).1, (hw i).2, by omega⟩, eval_X]
  have hx : eval (Y j).b (aeval (fun i => tu p N S (w i) 1) Q) = aeval β Q := by
    refine (TraceCongruenceModPrimePower.ring_aeval (eval (Y j).b) (fun i => tu p N S (w i) 1) Q).trans ?_
    exact congrArg (fun t => aeval t Q) (funext htu : (⇑(eval (Y j).b) ∘ fun i => tu p N S (w i) 1) = β)
  rw [hx]
  refine TraceCongruenceModPrimePower.dvd_aeval (k + c) β (fun i => ((Y j).r (g i)).val.trace) (fun i => ?_) Q ?_
  · obtain ⟨hg, -, -, hs, hP, hφ, hφg⟩ := hi i
    have hb : (β i : Ql p) = (AutomorphyLiftingStatement.gen (Y j).r (φ i)⁻¹).val.trace :=
      EsymmTraceFormula.trB (Y j) hN (hw i) ⟨1, by omega⟩ rfl hs hP hφ
    rw [TraceCongruenceModPrimePower.trace_gen] at hb
    have hb' : β i = ((Y j).r (φ i)⁻¹).val.trace := Subtype.ext hb
    have hgeq : g i = (φ i)⁻¹ * (φ i * g i) := by group
    have hF : φ i ∈ Gal F := hφ.1
    have hh : φ i * g i ∈ Gal F := mul_mem hF hg
    rw [hb']
    rw [hgeq]
    exact TraceCongruenceModPrimePower.cong_tr (Y j).at'.1.1 (inv_mem hF) hh (hMr _ hh hφg j)
  · have e := TraceCongruenceModPrimePower.ring_aeval (Ol p).subtype (fun i => ((Y j).r (g i)).val.trace) Q
    have e2 : ((Ol p).subtype ∘ fun i => ((Y j).r (g i)).val.trace) = fun i => (AutomorphyLiftingStatement.gen (Y j).r (g i)).val.trace :=
      funext fun i => (TraceCongruenceModPrimePower.trace_gen _ _).symm
    rw [e2] at e
    exact Subtype.ext (e.trans (hQ j))

end EigensystemApproximation
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem galoisValueApproximation_holds : GaloisValueApproximation := EigensystemApproximation.galoisValueApproximation_proof

end WeightedShifting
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
namespace AutomorphicCohomology
open WeightedShifting
namespace SatakeCoefficientField
variable {F : _root_.CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

lemma residueCardUnit_zpow_mem (E : Cf p) (w : _root_.AdelicSymplecticBasics.Pl F) (n : ℤ) : ((((qu p w ^ n : (Ol p)ˣ)) : Ol p) : _root_.AutomorphyLiftingStatement.Ql p) ∈ E := by
  have h1 : ((qu p w : Ol p) : _root_.AutomorphyLiftingStatement.Ql p) ∈ E := by
    unfold qu; split_ifs with h
    · rw [IsUnit.unit_spec]; simpa using E.natCast_mem _
    · simpa using E.one_mem
  have h2 : ∀ u : (Ol p)ˣ, (((u⁻¹ : (Ol p)ˣ) : Ol p) : _root_.AutomorphyLiftingStatement.Ql p) = ((u : Ol p) : _root_.AutomorphyLiftingStatement.Ql p)⁻¹ := fun u => by
    refine (eq_inv_of_mul_eq_one_left ?_)
    show ((((u⁻¹ : (Ol p)ˣ) : Ol p) * (u : Ol p) : Ol p) : _root_.AutomorphyLiftingStatement.Ql p) = ((1 : Ol p) : _root_.AutomorphyLiftingStatement.Ql p)
    rw [Units.inv_mul]
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    push_cast
    exact _root_.pow_mem h1 n
  · rw [zpow_negSucc, h2, Units.val_pow_eq_pow_val]
    push_cast
    exact _root_.InvMemClass.inv_mem (_root_.pow_mem h1 _)

def qE (E : Cf p) (w : _root_.AdelicSymplecticBasics.Pl F) (n : ℤ) : OE E :=
  ⟨((qu p w ^ n : (Ol p)ˣ) : Ol p), Subring.mem_inf.2 ⟨_root_.AutomorphicCohomology.SatakeCoefficientField.residueCardUnit_zpow_mem E w n, ((qu p w ^ n : (Ol p)ˣ) : Ol p).2⟩⟩

lemma integersInclusion_qE (E : Cf p) (w : _root_.AdelicSymplecticBasics.Pl F) (n : ℤ) : integersInclusion E (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E w n) = ((qu p w ^ n : (Ol p)ˣ) : Ol p) := rfl

variable (E : Cf p) (m : ℕ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (j : ℤ)

def tvE (w : _root_.AdelicSymplecticBasics.Pl F) (i : ℕ) (b : Bool) : MvPolynomial (IxG m S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ _root_.UnitaryLift.cP w ≠ w ∧ i ≤ m then
    C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E w (if b then j * (i : ℕ) else -(j * (i : ℕ)))) * _root_.MvPolynomial.X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, b) else 0

def sE (v : _root_.UnitaryTraceFormula.Ix (2 * m) S) : MvPolynomial (IxG m S) (OE E) :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = (v.2 : ℕ) then
    C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E v.1.1 ((a * (m - b) : ℕ) : ℤ)) * _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E m S j v.1.1 a true * _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E m S j (_root_.UnitaryLift.cP v.1.1) b false else 0

lemma map_heckeVariableOverIntegers (w : _root_.AdelicSymplecticBasics.Pl F) (i : ℕ) (b : Bool) :
    (_root_.AutomorphicCohomology.SatakeCoefficientField.tvE E m S j w i b).map (integersInclusion E) = _root_.WeightedShifting.tw p m S j (tv p m S w i b) := by
  unfold _root_.AutomorphicCohomology.SatakeCoefficientField.tvE tv
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : w ∉ S ∧ _root_.UnitaryLift.cP w ≠ w ∧ i ≤ m
    · rw [if_neg h0, if_neg h0, dif_pos h1, dif_pos h1, map_mul, map_C, map_X, _root_.AutomorphicCohomology.SatakeCoefficientField.integersInclusion_qE]
      simp only [_root_.WeightedShifting.tw, aeval_X]
    · rw [if_neg h0, if_neg h0, dif_neg h1, dif_neg h1]; simp

lemma map_sE (v : _root_.UnitaryTraceFormula.Ix (2 * m) S) : (_root_.AutomorphicCohomology.SatakeCoefficientField.sE E m S j v).map (integersInclusion E) = siegelSatake p m S j (_root_.MvPolynomial.X v) := by
  simp only [_root_.AutomorphicCohomology.SatakeCoefficientField.sE, siegelSatake, AlgHom.comp_apply, aeval_X, _root_.map_sum]
  refine _root_.Finset.sum_congr rfl fun a _ => _root_.Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [map_mul, map_mul, map_C, _root_.AutomorphicCohomology.SatakeCoefficientField.map_heckeVariableOverIntegers, _root_.AutomorphicCohomology.SatakeCoefficientField.map_heckeVariableOverIntegers, _root_.AutomorphicCohomology.SatakeCoefficientField.integersInclusion_qE, map_mul, map_mul]
    congr 2
    rw [show (_root_.WeightedShifting.tw p m S j) (C ((qu p v.1.1 : Ol p) ^ (a * (m - b)))) = C ((qu p v.1.1 : Ol p) ^ (a * (m - b))) from
      aeval_C _ _, zpow_natCast, Units.val_pow_eq_pow_val]
  · simp

variable (E₀ : _root_.CharactersWithLocalConditions.Fld)
abbrev SpI : Type := {v : _root_.UnitaryTraceFormula.Ix (2 * m) S // UnitarySimilitudeShimura.SplitE E₀ v.1.1 ∧ UnitarySimilitudeShimura.SplitE E₀ (_root_.UnitaryLift.cP v.1.1)}

def satakeOverIntegers : MvPolynomial (_root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀) (OE E) →+* MvPolynomial (IxG m S) (OE E) :=
  (bind₁ fun v : _root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀ => _root_.AutomorphicCohomology.SatakeCoefficientField.sE E m S j v.1).toRingHom

lemma satakeOverIntegers_C (o : OE E) : _root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers E m S j E₀ (C o) = C o := by simp [_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers]

lemma satE_X (v : _root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀) : _root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers E m S j E₀ (_root_.MvPolynomial.X v) = _root_.AutomorphicCohomology.SatakeCoefficientField.sE E m S j v.1 := by simp [_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers]

lemma map_satakeOverIntegers (Q : MvPolynomial (_root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀) (OE E)) :
    (_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers E m S j E₀ Q).map (integersInclusion E) = siegelSatake p m S j ((rename _root_.Subtype.val Q).map (integersInclusion E)) := by
  induction Q using MvPolynomial.induction_on with
  | C o =>
    rw [_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers_C, map_C, rename_C, map_C]
    exact (aeval_C _ _).symm.trans (by rw [siegelSatake, AlgHom.comp_apply, aeval_C]; exact (aeval_C _ _).symm)
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, map_mul, hP, _root_.AutomorphicCohomology.SatakeCoefficientField.satE_X, _root_.AutomorphicCohomology.SatakeCoefficientField.map_sE, map_mul, rename_X, map_mul, map_X, map_mul]

lemma heckeVariableOverIntegers_mem_supported {w : _root_.AdelicSymplecticBasics.Pl F} (hw : UnitarySimilitudeShimura.SplitE E₀ w) (i : ℕ) (b : Bool) :
    _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E m S j w i b ∈ supported (OE E) {s : IxG m S | UnitarySimilitudeShimura.SplitE E₀ s.1.1} := by
  unfold _root_.AutomorphicCohomology.SatakeCoefficientField.tvE
  by_cases h0 : i = 0
  · rw [if_pos h0]; exact one_mem _
  · rw [if_neg h0]
    by_cases h1 : w ∉ S ∧ _root_.UnitaryLift.cP w ≠ w ∧ i ≤ m
    · rw [dif_pos h1]
      exact mul_mem (by simpa using (supported (OE E) _).algebraMap_mem _) (X_mem_supported.2 hw)
    · rw [dif_neg h1]; exact zero_mem _

lemma satE_supp (Q : MvPolynomial (_root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀) (OE E)) :
    _root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers E m S j E₀ Q ∈ supported (OE E) {s : IxG m S | UnitarySimilitudeShimura.SplitE E₀ s.1.1} := by
  induction Q using MvPolynomial.induction_on with
  | C o => rw [_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers_C]; simpa using (supported (OE E) _).algebraMap_mem o
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P v hP =>
    rw [map_mul, _root_.AutomorphicCohomology.SatakeCoefficientField.satE_X]
    refine mul_mem hP (_root_.Subalgebra.sum_mem _ fun a _ => _root_.Subalgebra.sum_mem _ fun b _ => ?_)
    split_ifs
    · exact mul_mem (mul_mem (by simpa using (supported (OE E) _).algebraMap_mem _) (_root_.AutomorphicCohomology.SatakeCoefficientField.heckeVariableOverIntegers_mem_supported E m S j E₀ v.2.1 _ _))
        (_root_.AutomorphicCohomology.SatakeCoefficientField.heckeVariableOverIntegers_mem_supported E m S j E₀ v.2.2 _ _)
    · exact zero_mem _

lemma kill {ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ} {J : Type} (Y : J → GPt p ι E₀ (2 * m) S) {E' : Cf p} {K : ℕ}
    (x : MvPolynomial (IxG m S) (OE E) →+* _root_.FramedDeformation.Trc E' K) (hk : _root_.WeightedShifting.KillP (SpV E₀) x ((_root_.WeightedShifting.galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j)))
    (Q : MvPolynomial (_root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀) (OE E)) (hQ : ∀ i, eval₂ (integersInclusion E) (fun v => (Y i).b v.1) Q = 0) :
    x (_root_.AutomorphicCohomology.SatakeCoefficientField.satakeOverIntegers E m S j E₀ Q) = 0 := by
  refine hk _ (fun s hs => (mem_supported.1 (_root_.AutomorphicCohomology.SatakeCoefficientField.satE_supp E m S j E₀ Q)) hs) ?_
  rw [_root_.AutomorphicCohomology.SatakeCoefficientField.map_satakeOverIntegers]
  refine Ideal.mem_map_of_mem _ ?_
  simp only [_root_.WeightedShifting.galoisPointVanishingIdeal, Ideal.mem_iInf, _root_.RingHom.mem_ker]
  intro i
  rw [eval_map, eval₂_rename]
  exact hQ i

end SatakeCoefficientField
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
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckeSubalgebraInclusion
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def SplitSatakeImageSubring (a b : ℕ) (E₀ : Fld) (S : Finset (Pl F)) (E : Cf p) : Subring (MvPolynomial (IxG a S ⊕ IxG b S) (OE E)) where
  carrier := {f | ∃ g : MvPolynomial (IxG (a + b) S) (OE E), (∀ v ∈ g.vars, SpV E₀ v) ∧
    f.map (integersInclusion E) = parabolicSatake p a b S (g.map (integersInclusion E))}
  mul_mem' := by
    rintro f f' ⟨g, hg, hf⟩ ⟨g', hg', hf'⟩
    refine ⟨g * g', fun v hv => ?_, by rw [map_mul, map_mul, map_mul, hf, hf']⟩
    rcases Finset.mem_union.1 (vars_mul g g' hv) with h | h
    exacts [hg v h, hg' v h]
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨g, hg, hf⟩ ⟨g', hg', hf'⟩
    refine ⟨g + g', fun v hv => ?_, by rw [map_add, map_add, map_add, hf, hf']⟩
    rcases Finset.mem_union.1 (vars_add_subset g g' hv) with h | h
    exacts [hg v h, hg' v h]
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨g, hg, hf⟩
    exact ⟨-g, by rw [vars_neg]; exact hg, by rw [map_neg, map_neg, map_neg, hf]⟩
def Apr (a b : ℕ) (E₀ : Fld) (S : ℕ → Finset (Pl F)) (E : Cf p) :
    Subring (∀ n, MvPolynomial (IxG a (S n) ⊕ IxG b (S n)) (OE E)) where
  carrier := {f | ∀ n, f n ∈ SplitSatakeImageSubring a b E₀ (S n) E}
  mul_mem' hf hg n := (SplitSatakeImageSubring a b E₀ (S n) E).mul_mem (hf n) (hg n)
  one_mem' n := (SplitSatakeImageSubring a b E₀ (S n) E).one_mem
  add_mem' hf hg n := (SplitSatakeImageSubring a b E₀ (S n) E).add_mem (hf n) (hg n)
  zero_mem' n := (SplitSatakeImageSubring a b E₀ (S n) E).zero_mem
  neg_mem' hf n := (SplitSatakeImageSubring a b E₀ (S n) E).neg_mem (hf n)
theorem nrm (E' : Cf p) (K : ℕ) (o : OE E') (h : NormFunctor.mkT E' K o = 0) :
    ‖((integersInclusion E' o : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  have := LocalLiftingRing.norm_of_dvd h
  show ‖((o : OE E') : Ql p)‖ ≤ _
  simpa [norm_pow] using this
theorem normp : ‖(p : Ql p)‖ ≤ 1 := (LocalLiftingRing.norm_l (l := p)).le
def cH (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U :=
  (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) _).comp
    ((algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))).comp (Ideal.Quotient.mk (ultrafilterNullIdeal p U)))
theorem clsU_eq_cH (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f : ℕ → Ol p) : ultraproductClass U f = cH U f := rfl
theorem ultraClass_eq_zero_of_null (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f : ℕ → Ol p) (h : f ∈ ultrafilterNullSequences p U) : ultraproductClass U f = 0 := by
  have h' : Ideal.Quotient.mk (ultrafilterNullIdeal p U) f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  rw [clsU_eq_cH, cH, RingHom.comp_apply, RingHom.comp_apply, h', map_zero, map_zero]
theorem integersInclusion_incO {E E' : Cf p} (h : E ≤ E') (o : OE E) : integersInclusion E' (NormFunctor.incO h o) = integersInclusion E o := rfl
section core
variable (a b : ℕ) (E₀ : Fld) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p)
  (E' : ℕ → Cf p) (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc (E' n) (Kn n))
  (I : ∀ n, Ideal (LeviHeckeRing p a b (S n)))
theorem core (hKill : ∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) (x n) ((I n).comap (parabolicSatake p a b (S n))))
    (hK : Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop)
    (t : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E)) (o : ∀ n, OE (E' n)) (ht : ∀ n, ∀ v ∈ (t n).vars, SpV E₀ v)
    (hI : ∀ᶠ n in (U : Filter ℕ), parabolicSatake p a b (S n) ((t n).map (integersInclusion E)) ∈ I n)
    (ho : ∀ᶠ n in (U : Filter ℕ), NormFunctor.mkT (E' n) (Kn n) (o n) = x n (t n)) :
    ultraproductClass U (fun n => integersInclusion (E' n) (o n)) = 0 := by
  apply ultraClass_eq_zero_of_null
  intro k
  filter_upwards [hKill, hI, ho, hK.eventually_ge_atTop k] with n h1 h2 h3 h4
  have h5 : x n (t n) = 0 := h1 (t n) (ht n) h2
  rw [h5] at h3
  exact (nrm (E' n) (Kn n) (o n) h3).trans (pow_le_pow_of_le_one (norm_nonneg _) normp h4)
end core
end HeckeSubalgebraInclusion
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
namespace TriangularNumberExponents
open HeckeSubalgebraInclusion UniversalFactorCoefficients
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def tri (k : ℕ) : ℕ := ∑ m ∈ Finset.range k, m
theorem tri_add (i j : ℕ) : tri (i + j) = tri i + tri j + i * j := by
  induction j with
  | zero => simp [tri]
  | succ j ih =>
    simp only [tri] at *
    rw [show i + (j + 1) = (i + j) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
def al (σ : Bool) (b i : ℕ) : ℕ := if σ then tri i + i * b else tri i
def be (σ : Bool) (a j : ℕ) : ℕ := if σ then tri j else tri j + a * j
theorem expo (σ : Bool) (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    tri (i + j) + (if σ then i * (b - j) else (a - i) * j) = al σ b i + be σ a j := by
  have t := tri_add i j
  cases σ
  · have h : (a - i) * j + i * j = a * j := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
    simp only [al, be, Bool.false_eq_true, if_false]; linarith
  · have h : i * (b - j) + i * j = i * b := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
    simp only [al, be, if_true]; linarith
def uE (E : Cf p) (υ : (Ol p)ˣ) (h : ((υ : Ol p) : Ql p) ∈ E) : (OE E)ˣ where
  val := ⟨((υ : Ol p) : Ql p), ⟨h, (υ : Ol p).2⟩⟩
  inv := ⟨(((υ⁻¹ : (Ol p)ˣ) : Ol p) : Ql p), ⟨by
    have e : (((υ⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = (((υ : Ol p) : Ql p))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      have := congrArg Subtype.val υ.mul_inv
      exact this
    show _ ∈ E
    rw [e]; exact E.inv_mem h, ((υ⁻¹ : (Ol p)ˣ) : Ol p).2⟩⟩
  val_inv := Subtype.ext (by
    have := congrArg Subtype.val υ.mul_inv
    exact this)
  inv_val := Subtype.ext (by
    have := congrArg Subtype.val υ.inv_mul
    exact this)
theorem integersInclusion_uE (E : Cf p) (υ : (Ol p)ˣ) (h : ((υ : Ol p) : Ql p) ∈ E) : integersInclusion E (uE E υ h : OE E) = υ := rfl
theorem residueCardUnit_mem (E : Cf p) (w : Pl F) : ((qu p w : Ol p) : Ql p) ∈ E := by
  unfold qu
  split_ifs with h
  · simp only [IsUnit.unit_spec]
    exact_mod_cast IntermediateField.natCast_mem E _
  · simp
def residueCardIntegralUnit (E : Cf p) (w : Pl F) : (OE E)ˣ := uE E (qu p w) (residueCardUnit_mem E w)
def tvO (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) (σ : Bool) : MvPolynomial (IxG m S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ m then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, σ) else 0
theorem integralHeckeVariable_map (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) (σ : Bool) :
    (tvO E m S w i σ).map (integersInclusion E) = tv p m S w i σ := by
  unfold tvO tv; split_ifs <;> simp
theorem const_mem (a b : ℕ) (E₀ : Fld) (S : Finset (Pl F)) (E : Cf p) (c : OE E) : C c ∈ HeckeSubalgebraInclusion.SplitSatakeImageSubring a b E₀ S E :=
  ⟨C c, by simp, by simp [parabolicSatake]⟩
end TriangularNumberExponents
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
namespace UltraproductPoint
open HeckeSubalgebraInclusion
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem mem_Ap {a b : ℕ} {E₀ : Fld} {S : Finset (Pl F)} {E : Cf p} {f : MvPolynomial (IxG a S ⊕ IxG b S) (OE E)} :
    f ∈ SplitSatakeImageSubring a b E₀ S E ↔ ∃ g : MvPolynomial (IxG (a + b) S) (OE E), (∀ v ∈ g.vars, SpV E₀ v) ∧
      f.map (integersInclusion E) = parabolicSatake p a b S (g.map (integersInclusion E)) := Iff.rfl
theorem mem_Apr {a b : ℕ} {E₀ : Fld} {S : ℕ → Finset (Pl F)} {E : Cf p}
    {f : ∀ n, MvPolynomial (IxG a (S n) ⊕ IxG b (S n)) (OE E)} :
    f ∈ Apr a b E₀ S E ↔ ∀ n, f n ∈ SplitSatakeImageSubring a b E₀ (S n) E := Iff.rfl
section main
variable {a b : ℕ} {E₀ : Fld} {S : ℕ → Finset (Pl F)} {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime] {E : Cf p}
  {E' : ℕ → Cf p} {Kn : ℕ → ℕ} (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc (E' n) (Kn n))
  {I : ∀ n, Ideal (LeviHeckeRing p a b (S n))}
def gw (f : Apr a b E₀ S E) (n : ℕ) : MvPolynomial (IxG (a + b) (S n)) (OE E) := Classical.choose (mem_Ap.1 (f.2 n))
theorem gw_vars_and_map_eq_satL (f : Apr a b E₀ S E) (n : ℕ) : (∀ v ∈ (gw f n).vars, SpV E₀ v) ∧
    (f.1 n).map (integersInclusion E) = parabolicSatake p a b (S n) ((gw f n).map (integersInclusion E)) := Classical.choose_spec (mem_Ap.1 (f.2 n))
def lifts (f : Apr a b E₀ S E) (n : ℕ) : OE (E' n) := Classical.choose (Ideal.Quotient.mk_surjective (x n (gw f n)))
theorem lifts_spec (f : Apr a b E₀ S E) (n : ℕ) : NormFunctor.mkT (E' n) (Kn n) (lifts x f n) = x n (gw f n) :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective (x n (gw f n)))
variable (hKill : ∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) (x n) ((I n).comap (parabolicSatake p a b (S n))))
  (hK : Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop)
include hKill hK
theorem val (f : Apr a b E₀ S E) (g : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E)) (o : ∀ n, OE (E' n))
    (hg : ∀ n, ∀ v ∈ (g n).vars, SpV E₀ v) (hf : ∀ n, (f.1 n).map (integersInclusion E) = parabolicSatake p a b (S n) ((g n).map (integersInclusion E)))
    (ho : ∀ n, NormFunctor.mkT (E' n) (Kn n) (o n) = x n (g n)) :
    ultraproductClass U (fun n => integersInclusion (E' n) (lifts x f n)) = ultraproductClass U (fun n => integersInclusion (E' n) (o n)) := by
  have h := core a b E₀ S U E E' Kn x I hKill hK (fun n => gw f n - g n) (fun n => lifts x f n - o n)
    (fun n v hv => by
      rcases Finset.mem_union.1 (vars_sub_subset _ hv) with h | h
      exacts [(gw_vars_and_map_eq_satL f n).1 v h, hg n v h])
    (Filter.Eventually.of_forall fun n => by
      rw [map_sub, map_sub, ← (gw_vars_and_map_eq_satL f n).2, ← hf n, sub_self]; exact (I n).zero_mem)
    (Filter.Eventually.of_forall fun n => by rw [map_sub, map_sub, lifts_spec, ho])
  rw [clsU_eq_cH] at h
  rw [clsU_eq_cH, clsU_eq_cH, ← sub_eq_zero, ← map_sub]
  convert h using 2
  funext n; simp
def limitPoint : Apr a b E₀ S E →+* UltraproductAlgebraicClosure p U where
  toFun f := ultraproductClass U (fun n => integersInclusion (E' n) (lifts x f n))
  map_one' := by
    rw [val x hKill hK 1 (fun _ => 1) (fun _ => 1) (fun n v hv => by simp at hv) (fun n => by simp) (fun n => by simp),
      clsU_eq_cH]
    rw [show (fun n => integersInclusion (E' n) (1 : OE (E' n))) = (1 : ℕ → Ol p) from funext fun n => map_one _, map_one]
  map_mul' f f' := by
    rw [val x hKill hK (f * f') (fun n => gw f n * gw f' n) (fun n => lifts x f n * lifts x f' n)
      (fun n v hv => by
        rcases Finset.mem_union.1 (vars_mul _ _ hv) with h | h
        exacts [(gw_vars_and_map_eq_satL f n).1 v h, (gw_vars_and_map_eq_satL f' n).1 v h])
      (fun n => by
        show (f.1 n * f'.1 n).map (integersInclusion E) = _
        rw [map_mul, map_mul, map_mul, (gw_vars_and_map_eq_satL f n).2, (gw_vars_and_map_eq_satL f' n).2])
      (fun n => by rw [map_mul, map_mul, lifts_spec, lifts_spec]), clsU_eq_cH, clsU_eq_cH, clsU_eq_cH, ← map_mul]
    congr 1
  map_zero' := by
    rw [val x hKill hK 0 (fun _ => 0) (fun _ => 0) (fun n v hv => by simp at hv) (fun n => by simp) (fun n => by simp),
      clsU_eq_cH]
    rw [show (fun n => integersInclusion (E' n) (0 : OE (E' n))) = (0 : ℕ → Ol p) from funext fun n => map_zero _, map_zero]
  map_add' f f' := by
    rw [val x hKill hK (f + f') (fun n => gw f n + gw f' n) (fun n => lifts x f n + lifts x f' n)
      (fun n v hv => by
        rcases Finset.mem_union.1 (vars_add_subset _ _ hv) with h | h
        exacts [(gw_vars_and_map_eq_satL f n).1 v h, (gw_vars_and_map_eq_satL f' n).1 v h])
      (fun n => by
        show (f.1 n + f'.1 n).map (integersInclusion E) = _
        rw [map_add, map_add, map_add, (gw_vars_and_map_eq_satL f n).2, (gw_vars_and_map_eq_satL f' n).2])
      (fun n => by rw [map_add, map_add, lifts_spec, lifts_spec]), clsU_eq_cH, clsU_eq_cH, clsU_eq_cH, ← map_add]
    congr 1
theorem limitPoint_apply (f : Apr a b E₀ S E) : limitPoint x hKill hK f = ultraproductClass U (fun n => integersInclusion (E' n) (lifts x f n)) := rfl
theorem limitPoint_kill (f : Apr a b E₀ S E) (h : ∀ᶠ n in (U : Filter ℕ), (f.1 n).map (integersInclusion E) ∈ I n) : limitPoint x hKill hK f = 0 :=
  core a b E₀ S U E E' Kn x I hKill hK (gw f) (lifts x f) (fun n => (gw_vars_and_map_eq_satL f n).1)
    (by filter_upwards [h] with n hn; rw [← (gw_vars_and_map_eq_satL f n).2]; exact hn)
    (Filter.Eventually.of_forall fun n => lifts_spec x f n)
end main
end UltraproductPoint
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
namespace FactorCoefficientMembership
open HeckeSubalgebraInclusion UniversalFactorCoefficients TriangularNumberExponents
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def uF (E : Cf p) (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (σ : Bool) (i : ℕ) : MvPolynomial (IxG a S ⊕ IxG b S) (OE E) :=
  C (((residueCardIntegralUnit E w : (OE E)ˣ) : OE E) ^ al σ b i) * rename Sum.inl (tvO E a S w i σ)
def vF (E : Cf p) (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (σ : Bool) (j : ℕ) : MvPolynomial (IxG a S ⊕ IxG b S) (OE E) :=
  C (((residueCardIntegralUnit E w : (OE E)ˣ) : OE E) ^ be σ a j) * rename Sum.inr (tvO E b S w j σ)
section fam
variable (E : Cf p) (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (σ : Bool)
theorem uF0 : uF E a b S w σ 0 = 1 := by cases σ <;> simp [uF, al, tri, tvO]
theorem vF0 : vF E a b S w σ 0 = 1 := by cases σ <;> simp [vF, be, tri, tvO]
theorem uF_map_integersInclusion (i : ℕ) : (uF E a b S w σ i).map (integersInclusion E) =
    C ((qu p w : Ol p) ^ al σ b i) * rename Sum.inl (tv p a S w i σ) := by
  simp only [uF, map_mul, map_C, map_pow, map_rename, integralHeckeVariable_map]; rfl
theorem rightFactorCoeff_map (j : ℕ) : (vF E a b S w σ j).map (integersInclusion E) =
    C ((qu p w : Ol p) ^ be σ a j) * rename Sum.inr (tv p b S w j σ) := by
  simp only [vF, map_mul, map_C, map_pow, map_rename, integralHeckeVariable_map]; rfl
end fam
theorem convolution_swap {R : Type} [CommRing R] (a b : ℕ) (u v : ℕ → R) (k : ℕ) : cv b a v u k = cv a b u v k := by
  unfold cv; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i + j = k
  · rw [if_pos (show j + i = k by omega), if_pos h, mul_comm]
  · rw [if_neg (show ¬ j + i = k by omega), if_neg h]
theorem convolution_mem_heckeSubalgebra (a b : ℕ) (E₀ : Fld) (S : Finset (Pl F)) (E : Cf p) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w)
    (hs : UnitarySimilitudeShimura.SplitE E₀ w) (σ : Bool) (k : ℕ) :
    cv a b (uF E a b S w σ) (vF E a b S w σ) k ∈ HeckeSubalgebraInclusion.SplitSatakeImageSubring a b E₀ S E := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [convolution_zero_eq_one _ _ _ _ (uF0 E a b S w σ) (vF0 E a b S w σ)]; exact (HeckeSubalgebraInclusion.SplitSatakeImageSubring a b E₀ S E).one_mem
  by_cases hk : k ≤ a + b
  swap
  · have : cv a b (uF E a b S w σ) (vF E a b S w σ) k = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        simp only [Finset.mem_range] at hi hj; rw [if_neg (by omega)]
    rw [this]; exact (HeckeSubalgebraInclusion.SplitSatakeImageSubring a b E₀ S E).zero_mem
  refine ⟨C (((residueCardIntegralUnit E w : (OE E)ˣ) : OE E) ^ tri k) * X ((⟨w, hw.1, hw.2⟩, ⟨k, by omega⟩, σ) : IxG (a + b) S),
    fun v' hv' => ?_, ?_⟩
  · have h1 := vars_mul _ _ hv'
    rw [vars_C, Finset.empty_union, vars_X] at h1
    rw [Finset.mem_singleton.1 h1]; exact hs
  · simp only [parabolicSatake, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, map_C, map_X, cv, map_sum,
      Finset.mul_sum, Fin.val_mk]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    by_cases h : i + j = k
    · rw [if_pos h, if_pos h]
      subst h
      rw [map_mul, uF_map_integersInclusion, rightFactorCoeff_map]
      have hx : (qu p w : Ol p) ^ al σ b i * (qu p w : Ol p) ^ be σ a j =
          integersInclusion E (((residueCardIntegralUnit E w : (OE E)ˣ) : OE E) ^ tri (i + j)) * (qu p w : Ol p) ^ (if σ then i * (b - j) else (a - i) * j) := by
        rw [map_pow, show integersInclusion E ((residueCardIntegralUnit E w : (OE E)ˣ) : OE E) = (qu p w : Ol p) from rfl, ← pow_add, ← pow_add,
          expo σ a b i j (by omega) (by omega)]
      calc _ = C ((qu p w : Ol p) ^ al σ b i * (qu p w : Ol p) ^ be σ a j) *
            (rename Sum.inl (tv p a S w i σ) * rename Sum.inr (tv p b S w j σ)) := by rw [C_mul]; ring
        _ = _ := by rw [hx, C_mul]; ring
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
end FactorCoefficientMembership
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
namespace VariableIntegrality
open HeckeSubalgebraInclusion UniversalFactorCoefficients TriangularNumberExponents FactorCoefficientMembership
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem var_int (a b : ℕ) : ∃ D : ℕ, ∀ (E₀ : Fld) (S : Finset (Pl F)) (E : Cf p) (v : IxG a S ⊕ IxG b S),
    Sum.elim (fun v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) (fun v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) v →
    ∃ P : Polynomial (SplitSatakeImageSubring a b E₀ S E), P.Monic ∧ P.natDegree ≤ D ∧
      Polynomial.aeval (X v : MvPolynomial (IxG a S ⊕ IxG b S) (OE E)) P = 0 := by
  obtain ⟨D₁, h₁⟩ := UniversalFactorIntegrality.uFac_holds a b
  obtain ⟨D₂, h₂⟩ := UniversalFactorIntegrality.uFac_holds b a
  refine ⟨max D₁ D₂, fun E₀ S E v hv => ?_⟩
  rcases v with ⟨⟨w, hw1, hw2⟩, ⟨i, hi⟩, σ⟩ | ⟨⟨w, hw1, hw2⟩, ⟨j, hj⟩, σ⟩
  · obtain ⟨hs, hi0⟩ := hv
    have hi0' : i ≠ 0 := hi0
    obtain ⟨P, hm, hd, he⟩ := h₁ _ (SplitSatakeImageSubring a b E₀ S E) (uF E a b S w σ) (vF E a b S w σ) (uF0 E a b S w σ)
      (vF0 E a b S w σ) (convolution_mem_heckeSubalgebra a b E₀ S E w ⟨hw1, hw2⟩ hs σ) i (Nat.pos_of_ne_zero hi0') (by omega)
    let r : SplitSatakeImageSubring a b E₀ S E := ⟨C ((((residueCardIntegralUnit E w)⁻¹ : (OE E)ˣ) : OE E) ^ al σ b i), const_mem a b E₀ S E _⟩
    refine ⟨P.scaleRoots r, (Polynomial.monic_scaleRoots_iff r).2 hm,
      by rw [Polynomial.natDegree_scaleRoots]; exact hd.trans (le_max_left _ _), ?_⟩
    have key := Polynomial.scaleRoots_aeval_eq_zero (r := r) he
    have heq : (X (Sum.inl ((⟨w, hw1, hw2⟩, ⟨i, hi⟩, σ) : IxG a S)) : MvPolynomial (IxG a S ⊕ IxG b S) (OE E)) =
        algebraMap (SplitSatakeImageSubring a b E₀ S E) _ r * uF E a b S w σ i := by
      show _ = C ((((residueCardIntegralUnit E w)⁻¹ : (OE E)ˣ) : OE E) ^ al σ b i) * uF E a b S w σ i
      rw [uF, tvO, if_neg hi0', dif_pos ⟨hw1, hw2, by omega⟩, rename_X, ← mul_assoc, ← C_mul, ← mul_pow,
        Units.inv_mul, one_pow, C_1, one_mul]
    rw [heq]; exact key
  · obtain ⟨hs, hj0⟩ := hv
    have hj0' : j ≠ 0 := hj0
    obtain ⟨P, hm, hd, he⟩ := h₂ _ (SplitSatakeImageSubring a b E₀ S E) (vF E a b S w σ) (uF E a b S w σ) (vF0 E a b S w σ)
      (uF0 E a b S w σ) (fun k => by
        show cv b a _ _ k ∈ _
        rw [convolution_swap]; exact convolution_mem_heckeSubalgebra a b E₀ S E w ⟨hw1, hw2⟩ hs σ k) j (Nat.pos_of_ne_zero hj0') (by omega)
    let r : SplitSatakeImageSubring a b E₀ S E := ⟨C ((((residueCardIntegralUnit E w)⁻¹ : (OE E)ˣ) : OE E) ^ be σ a j), const_mem a b E₀ S E _⟩
    refine ⟨P.scaleRoots r, (Polynomial.monic_scaleRoots_iff r).2 hm,
      by rw [Polynomial.natDegree_scaleRoots]; exact hd.trans (le_max_right _ _), ?_⟩
    have key := Polynomial.scaleRoots_aeval_eq_zero (r := r) he
    have heq : (X (Sum.inr ((⟨w, hw1, hw2⟩, ⟨j, hj⟩, σ) : IxG b S)) : MvPolynomial (IxG a S ⊕ IxG b S) (OE E)) =
        algebraMap (SplitSatakeImageSubring a b E₀ S E) _ r * vF E a b S w σ j := by
      show _ = C ((((residueCardIntegralUnit E w)⁻¹ : (OE E)ˣ) : OE E) ^ be σ a j) * vF E a b S w σ j
      rw [vF, tvO, if_neg hj0', dif_pos ⟨hw1, hw2, by omega⟩, rename_X, ← mul_assoc, ← C_mul, ← mul_pow,
        Units.inv_mul, one_pow, C_1, one_mul]
    rw [heq]; exact key
end VariableIntegrality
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
namespace HeckeLyingOver
theorem leviSatakeLyingOver : LeviSatakeLyingOver₂ := by
  intro a b F _ _ p _ E₀ S U _ E E' hE Kn x I hS hU hK hLin hKill
  obtain ⟨D, hD⟩ := VariableIntegrality.var_int (F := F) (p := p) a b
  let A := HeckeSubalgebraInclusion.Apr a b E₀ S E
  let C' := integralClosure A (∀ n, MvPolynomial (IxG a (S n) ⊕ IxG b (S n)) (OE E))
  let J : Ideal C' :=
    { carrier := {c | ∀ᶠ n in (U : Filter ℕ),
        ((c : ∀ n, MvPolynomial (IxG a (S n) ⊕ IxG b (S n)) (OE E)) n).map (integersInclusion E) ∈ I n}
      add_mem' := fun {c d} hc hd => by
        filter_upwards [hc, hd] with n h1 h2
        simp only [Subalgebra.coe_add, Pi.add_apply, map_add]; exact add_mem h1 h2
      zero_mem' := Filter.Eventually.of_forall fun n => by simp
      smul_mem' := fun c d hd => by
        filter_upwards [hd] with n h
        simp only [smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply, map_mul]; exact Ideal.mul_mem_left _ _ h }
  obtain ⟨ψ, hψ1, hψ2⟩ := AbstractLyingOver.lyAbs A C' (UltraproductAlgebraicClosure p U) (UltraproductPoint.limitPoint x hKill hK) J
    (fun f hf => UltraproductPoint.limitPoint_kill x hKill hK f hf)
  let e : C'.toSubring →+* C' :=
    { toFun := fun c => ⟨c.1, c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨C'.toSubring, ψ.comp e, ⟨fun o => ?_, fun v hv => ?_, fun f hf => ?_⟩, fun g f o hg hf ho => ?_⟩
  · let c : A := ⟨fun n => C (o n), UltraproductPoint.mem_Apr.2 fun n => TriangularNumberExponents.const_mem a b E₀ (S n) E (o n)⟩
    refine ⟨(algebraMap A C' c).2, ?_⟩
    show ψ (algebraMap A C' c) = _
    rw [hψ1, UltraproductPoint.limitPoint_apply, UltraproductPoint.val x hKill hK c (fun n => C (o n)) (fun n => NormFunctor.incO (hE n) (o n))
      (fun n v hv => by simp at hv) (fun n => by simp [c, parabolicSatake]) (fun n => (hLin n (o n)).symm)]
    rfl
  · rw [Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact ProductIntegrality.piInt (fun n => HeckeSubalgebraInclusion.SplitSatakeImageSubring a b E₀ (S n) E) A (fun f hf => UltraproductPoint.mem_Apr.2 hf) D _
      fun n => hD E₀ (S n) E (v n) (hv n)
  · exact hψ2 (e f) hf
  · let c : A := ⟨f.1, UltraproductPoint.mem_Apr.2 fun n => UltraproductPoint.mem_Ap.2 ⟨g n, hg n, hf n⟩⟩
    show ψ (algebraMap A C' c) = _
    rw [hψ1, UltraproductPoint.limitPoint_apply, UltraproductPoint.val x hKill hK c g o hg hf ho]
end HeckeLyingOver
theorem leviSatakeLyingOver_holds : LeviSatakeLyingOver₂ := HeckeLyingOver.leviSatakeLyingOver
end WeightedShifting
end
end
