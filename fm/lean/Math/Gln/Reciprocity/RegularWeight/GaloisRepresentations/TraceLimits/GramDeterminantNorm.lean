import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical Kronecker
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramKroneckerDeterminant
variable {R : Type} [CommRing R] {m : ℕ} {ι : Type}

def matrixOfEntryRows (X : ι → Matrix (Fin m) (Fin m) R) : Matrix ι (Fin m × Fin m) R := Matrix.of fun l ij => X l ij.1 ij.2
def matrixOfTransposedColumns (X : ι → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) ι R := Matrix.of fun ij k => X k ij.2 ij.1

theorem row_col (X : ι → Matrix (Fin m) (Fin m) R) :
    matrixOfEntryRows X * matrixOfTransposedColumns X = Matrix.of fun l k => (X l * X k).trace := by
  ext l k
  simp [matrixOfEntryRows, matrixOfTransposedColumns, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]

theorem row_kron (X : ι → Matrix (Fin m) (Fin m) R) (S : Matrix (Fin m) (Fin m) R) :
    matrixOfEntryRows X * (S.transpose ⊗ₖ S) = matrixOfEntryRows fun l => S * X l * S := by
  ext l ij
  simp only [matrixOfEntryRows, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem row_kron_col (X : ι → Matrix (Fin m) (Fin m) R) (S : Matrix (Fin m) (Fin m) R) :
    matrixOfEntryRows X * (S.transpose ⊗ₖ S) * matrixOfTransposedColumns X = Matrix.of fun l k => (S * X l * S * X k).trace := by
  rw [row_kron]
  ext l k
  simp [matrixOfEntryRows, matrixOfTransposedColumns, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]

theorem det_gram (X : Fin m × Fin m → Matrix (Fin m) (Fin m) R) (S : Matrix (Fin m) (Fin m) R) :
    (Matrix.of fun l k => (S * X l * S * X k).trace).det =
      (Matrix.of fun l k => (X l * X k).trace).det * (S.det ^ m * S.det ^ m) := by
  rw [← row_kron_col, ← row_col, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_kronecker,
    Matrix.det_transpose]
  simp only [Fintype.card_fin]
  ring

end GramKroneckerDeterminant
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TranslatedGramNorm
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ} {E : Cf p}

theorem norm_det_unit (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) : ‖(((R' σ).det : OE E) : Ql p)‖ = 1 := by
  have h1 : (R' σ).det * (R' σ⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  have h2 := congrArg (fun o : OE E => ‖(o : Ql p)‖) h1
  simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one] at h2
  have a1 := LocalLiftingRing.nle (R' σ).det
  have a2 := LocalLiftingRing.nle (R' σ⁻¹).det
  nlinarith [norm_nonneg (((R' σ).det : OE E) : Ql p), norm_nonneg (((R' σ⁻¹).det : OE E) : Ql p)]

theorem norm_prime_pow_le_norm_det_translated_gram (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (a₀ : ℕ) (g : Fin m × Fin m → H)
    (hG : GramDetValuationLe R' a₀ g) :
    ‖(p : Ql p)‖ ^ a₀ ≤ ‖(Matrix.of fun l k => (((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p)).det‖ := by
  have e1 : (Matrix.of fun l k => (((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p)) =
      (OE E).subtype.mapMatrix (Matrix.of fun l k => (R' σ * R' (g l) * R' σ * R' (g k)).trace) := by
    ext l k; simp [map_mul, mul_assoc]
  have e0 : (Matrix.of fun k l => (((R' (g k * g l)).trace : OE E) : Ql p)) =
      (OE E).subtype.mapMatrix (Matrix.of fun l k => (R' (g l) * R' (g k)).trace) := by
    ext; simp [map_mul]
  unfold GramDetValuationLe at hG
  rw [e0, ← RingHom.map_det] at hG
  rw [e1, ← RingHom.map_det, GramKroneckerDeterminant.det_gram]
  simp only [map_mul, map_pow, norm_mul, norm_pow]
  rw [show ((OE E).subtype (R' σ).det) = (((R' σ).det : OE E) : Ql p) from rfl, norm_det_unit]
  simpa using hG

theorem norm_keep {x y : Ql p} {a M : ℕ} (hx : ‖(p : Ql p)‖ ^ a ≤ ‖x‖) (hM : a < M) (h : Cg p M y x) :
    ‖(p : Ql p)‖ ^ a ≤ ‖y‖ := by
  by_contra hy
  rw [not_le] at hy
  have h3 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have e : x = y + (x - y) := by ring
    conv_lhs => rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  have h4 : ‖x - y‖ < ‖(p : Ql p)‖ ^ a := by
    rw [norm_sub_rev]; exact lt_of_le_of_lt h (UltrafilterLimitHom.pow_lt hM)
  exact absurd (h3.trans_lt (max_lt hy h4)) (not_lt.2 hx)

theorem gram_norm (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (a₀ M : ℕ) (g : Fin m × Fin m → H)
    (hG : GramDetValuationLe R' a₀ g) (hM : a₀ < M) (f : H → Ql p)
    (hf : ∀ l k, f (σ * g l * (σ * g k)) ∈ Ol p ∧
      Cg p M (f (σ * g l * (σ * g k))) (((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p)) :
    ‖(p : Ql p)‖ ^ a₀ ≤ ‖(Matrix.of fun l k => f (σ * g l * (σ * g k))).det‖ := by
  refine norm_keep (norm_prime_pow_le_norm_det_translated_gram R' σ a₀ g hG) hM ?_
  have := IntegerNormCongruence.cg_det M (Matrix.of fun l k => UltrafilterLimitHom.toL (f (σ * g l * (σ * g k))))
    (Matrix.of fun l k => UltrafilterLimitHom.toL ((((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p)))
    (fun l k => by
      simp only [Matrix.of_apply]
      rw [UltrafilterLimitHom.coe_toIntegral_of_mem (hf l k).1, UltrafilterLimitHom.coe_toIntegral_of_mem (UltrafilterLimitHom.mem_padicClosureIntegers_of_mem_integers (Subtype.prop _))]
      exact (hf l k).2)
  have e : ∀ F : Fin m × Fin m → Fin m × Fin m → Ql p, (∀ l k, F l k ∈ Ol p) →
      (((Matrix.of fun l k => UltrafilterLimitHom.toL (F l k)).det : Ol p) : Ql p) = (Matrix.of F).det := by
    intro F hF
    rw [show (((Matrix.of fun l k => UltrafilterLimitHom.toL (F l k)).det : Ol p) : Ql p) =
      (Ol p).subtype (Matrix.of fun l k => UltrafilterLimitHom.toL (F l k)).det from rfl, RingHom.map_det]
    congr 1; ext l k; simp [UltrafilterLimitHom.coe_toIntegral_of_mem (hF l k)]
  convert this using 2
  · convert (e (fun l k => f (σ * g l * (σ * g k))) fun l k => (hf l k).1).symm
  · convert (e (fun l k => (((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p))
      fun l k => UltrafilterLimitHom.mem_padicClosureIntegers_of_mem_integers (Subtype.prop _)).symm

end TranslatedGramNorm
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramNonvanishing
open TraceSeparationStatements UltrafilterLimitHom
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ}

def gS (a : ℕ → H → Ol p) (σ : H) (g : Fin m × Fin m → H) : Matrix (Fin m × Fin m) (Fin m × Fin m) (ℕ → Ol p) :=
  Matrix.of fun l k n => a n (σ * g l * (σ * g k))
def gN (a : ℕ → H → Ol p) (σ : H) (g : Fin m × Fin m → H) (n : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) (Ol p) :=
  Matrix.of fun l k => a n (σ * g l * (σ * g k))

theorem eval_mapMatrix_gS (a : ℕ → H → Ol p) (σ : H) (g : Fin m × Fin m → H) (n : ℕ) :
    (Pi.evalRingHom (fun _ : ℕ => Ol p) n).mapMatrix (gS a σ g) = gN a σ g n := by ext; rfl

theorem det_ev (a : ℕ → H → Ol p) (σ : H) (g : Fin m × Fin m → H) (n : ℕ) : (gS a σ g).det n = (gN a σ g n).det := by
  rw [← eval_mapMatrix_gS, ← RingHom.map_det]; rfl

theorem adj_ev (a : ℕ → H → Ol p) (σ : H) (g : Fin m × Fin m → H) (n : ℕ) (k l : Fin m × Fin m) :
    (gS a σ g).adjugate k l n = (gN a σ g n).adjugate k l := by
  rw [← eval_mapMatrix_gS, ← RingHom.map_adjugate]; rfl

theorem inW_eq {c : ℕ} {s : H →* ℤ_[p]ˣ} {x y : H} (h : sQ s x = sQ s y) (hx : IsNotCongruentOneModPow c s x) : IsNotCongruentOneModPow c s y := by
  unfold IsNotCongruentOneModPow at *; rwa [← h]

theorem inW_mul_of_character_eq_one {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} (hσ : IsNotCongruentOneModPow c s σ) (hg : ∀ k, s (g k) = 1)
    (l : Fin m × Fin m) : IsNotCongruentOneModPow c s (σ * g l) :=
  inW_eq (by rw [CharacterSquareKernel.sQ_mul, CharacterSquareKernel.sQ_ker s (hg l), mul_one]) hσ

theorem weightHypotheses_sigma_mul_sigma {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} (hσ : IsNotCongruentOneModPow c s (σ * σ))
    (hg : ∀ k, s (g k) = 1) (l k : Fin m × Fin m) : IsNotCongruentOneModPow c s (σ * g l * (σ * g k)) :=
  inW_eq (by simp only [CharacterSquareKernel.sQ_mul, CharacterSquareKernel.sQ_ker s (hg l), CharacterSquareKernel.sQ_ker s (hg k), mul_one]) hσ

variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

structure TraceReproducingHypotheses (U : Ultrafilter ℕ) (ψ : (ℕ → Ol p) →+* K) (c : ℕ) (s : H →* ℤ_[p]ˣ) (σ : H) (g : Fin m × Fin m → H)
    (a₀ : ℕ) (a : ℕ → H → Ol p) {d : ℕ} (A : (ℕ → H) →* Matrix (Fin d) (Fin d) K) : Prop where
  onW : ∀ γ : ℕ → H, (∀ᶠ n in (U : Filter ℕ), IsNotCongruentOneModPow c s (γ n)) → (A γ).trace = ψ (fun n => a n (γ n))
  nrm : ∀ᶠ n in (U : Filter ℕ), ‖(p : Ql p)‖ ^ a₀ ≤ ‖(((gN a σ g n).det : Ol p) : Ql p)‖
  rep : ∀ᶠ n in (U : Filter ℕ), ∀ x, ¬ IsNotCongruentOneModPow c s x →
    (gN a σ g n).det * a n x = ∑ k, ∑ l, a n (x * (σ * g k)) * (gN a σ g n).adjugate k l * a n (σ * g l)

theorem gram_eq {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} {a₀ : ℕ} {a : ℕ → H → Ol p} {d : ℕ}
    {A : (ℕ → H) →* Matrix (Fin d) (Fin d) K} (hS : TraceReproducingHypotheses U ψ c s σ g a₀ a A) (hσ2 : IsNotCongruentOneModPow c s (σ * σ))
    (hg : ∀ k, s (g k) = 1) :
    (Matrix.of fun l k => (A ((fun _ => σ * g l) * fun _ => σ * g k)).trace) = ψ.mapMatrix (gS a σ g) := by
  ext l k
  have e : ((fun _ => σ * g l) * fun _ => σ * g k : ℕ → H) = fun _ => σ * g l * (σ * g k) := rfl
  rw [Matrix.of_apply, e, hS.onW (fun _ => σ * g l * (σ * g k))
    (Filter.Eventually.of_forall fun n => weightHypotheses_sigma_mul_sigma hσ2 hg l k)]
  rfl

theorem gram_ne {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} {a₀ : ℕ} {a : ℕ → H → Ol p} {d : ℕ}
    {A : (ℕ → H) →* Matrix (Fin d) (Fin d) K} (hL : IsUltralimitHom U ψ) (hS : TraceReproducingHypotheses U ψ c s σ g a₀ a A) (hσ2 : IsNotCongruentOneModPow c s (σ * σ))
    (hg : ∀ k, s (g k) = 1) :
    (Matrix.of fun l k => (A ((fun _ => σ * g l) * fun _ => σ * g k)).trace).det ≠ 0 := by
  rw [gram_eq hS hσ2 hg, ← RingHom.map_det]
  refine ne_of hL _ a₀ ?_
  filter_upwards [hS.nrm] with n hn
  rw [det_ev]; exact hn

end GramNonvanishing
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramSideCondition
open TraceSeparationStatements UltrafilterLimitHom GramNonvanishing
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ}
variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

theorem side_all (hGD : GramDim) (hL : IsUltralimitHom U ψ) {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H}
    {a₀ : ℕ} {a : ℕ → H → Ol p} {A : (ℕ → H) →* Matrix (Fin m) (Fin m) K} (hS : TraceReproducingHypotheses U ψ c s σ g a₀ a A)
    (hσ : IsNotCongruentOneModPow c s σ) (hσ2 : IsNotCongruentOneModPow c s (σ * σ)) (hg : ∀ k, s (g k) = 1) (γ : ℕ → H) :
    (A γ).trace = ψ (fun n => a n (γ n)) := by
  by_cases hγ : ∀ᶠ n in (U : Filter ℕ), IsNotCongruentOneModPow c s (γ n)
  · exact hS.onW γ hγ
  have hγ' : ∀ᶠ n in (U : Filter ℕ), ¬ IsNotCongruentOneModPow c s (γ n) := Ultrafilter.eventually_not.2 hγ
  have hne := gram_ne hL hS hσ2 hg
  have hG := gram_eq hS hσ2 hg
  have hf := (hGD K (ℕ → H) m (fun k _ => σ * g k) (fun k _ => σ * g k)).2.2.1 A hne γ
  have e1 : ∀ k, (A (γ * fun _ => σ * g k)).trace = ψ (fun n => a n (γ n * (σ * g k))) := by
    intro k
    rw [hS.onW _ (hγ'.mono fun n hn => by
      simp only [Pi.mul_apply]
      exact (CharacterSquareKernel.sqA_holds p H c s σ hσ).2.1 (γ n) (g k) hn (hg k))]
    rfl
  have e2 : ∀ l, (A (fun _ => σ * g l)).trace = ψ (fun n => a n (σ * g l)) := fun l =>
    hS.onW _ (Filter.Eventually.of_forall fun n => inW_mul_of_character_eq_one hσ hg l)
  apply mul_left_cancel₀ hne
  rw [hf]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  have e3 : ∀ k l, (Matrix.of fun l k => (A ((fun _ => σ * g l) * fun _ => σ * g k)).trace).det *
      ((A (γ * fun _ => σ * g k)).trace *
        ((Matrix.of fun l k => (A ((fun _ => σ * g l) * fun _ => σ * g k)).trace).det⁻¹ *
          (Matrix.of fun l k => (A ((fun _ => σ * g l) * fun _ => σ * g k)).trace).adjugate k l) *
        (A (fun _ => σ * g l)).trace) =
      ψ (fun n => a n (γ n * (σ * g k))) * ψ ((gS a σ g).adjugate k l) * ψ (fun n => a n (σ * g l)) := by
    intro k l
    have ha : ∀ M : Matrix (Fin m × Fin m) (Fin m × Fin m) (ℕ → Ol p), ψ.mapMatrix M k l = ψ (M k l) := fun M => rfl
    rw [e1, e2, hG, ← RingHom.map_adjugate, ha]
    have := mul_inv_cancel₀ (show (ψ.mapMatrix (gS a σ g)).det ≠ 0 by rw [← hG]; exact hne)
    linear_combination (ψ (fun n => a n (γ n * (σ * g k))) * ψ ((gS a σ g).adjugate k l) *
      ψ (fun n => a n (σ * g l))) * this
  simp only [e3]
  rw [hG, ← RingHom.map_det]
  simp only [← map_mul, ← map_sum]
  apply eq_of_ev hL
  filter_upwards [hS.rep, hγ'] with n hn hγn
  simp only [Finset.sum_apply, Pi.mul_apply, adj_ev, det_ev]
  rw [hn (γ n) hγn]

end GramSideCondition
end WeightedShifting
end
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistCharacterSequences
open TraceSeparationStatements UltrafilterLimitHom
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]

theorem eval_coe (Q : MvPolynomial H ℤ) (f : H → Ol p) :
    (((eval f (Q.map (Int.castRingHom (Ol p)))) : Ol p) : Ql p) =
      eval (fun g => ((f g : Ol p) : Ql p)) (Q.map (Int.castRingHom (Ql p))) := by
  rw [eval_map, eval_map, show (((eval₂ (Int.castRingHom (Ol p)) f Q) : Ol p) : Ql p) =
    (Ol p).subtype (eval₂ (Int.castRingHom (Ol p)) f Q) from rfl, eval₂_comp_left]
  congr 1

theorem seq_id {E' : Cf p} (N K n : ℕ) (t : H → OE E') (ht : IdN N K t) (Q : MvPolynomial (ℕ → H) ℤ)
    (hQ : ∀ (L : Type) [Field L] [CharZero L] (ρ : (ℕ → H) →* Matrix (Fin N) (Fin N) L),
      eval (fun γ => (ρ γ).trace) (Q.map (Int.castRingHom L)) = 0) :
    ‖((eval (fun γ : ℕ → H => integersInclusion E' (t (γ n))) (Q.map (Int.castRingHom (Ol p))) : Ol p) : Ql p)‖ ≤
      ‖(p : Ql p)‖ ^ K := by
  have h := ht (rename (fun γ : ℕ → H => γ n) Q) (fun L _ _ ρ => by
    rw [map_rename, eval_rename]
    exact hQ L (ρ.comp (Pi.evalMonoidHom (fun _ : ℕ => H) n)))
  rw [map_rename, eval_rename] at h
  unfold Cg at h
  rw [sub_zero] at h
  rw [eval_coe]
  exact h

variable {U : Ultrafilter ℕ} {K : Type} [Field K]

def sU (ψ : (ℕ → Ol p) →+* K) (s : H →* ℤ_[p]ˣ) : (ℕ → H) →* K where
  toFun γ := ψ (fun n => sO s (γ n))
  map_one' := by
    have e : (fun n => sO s ((1 : ℕ → H) n)) = 1 := funext fun n => integralCharacter_one s
    rw [e, map_one]
  map_mul' x y := by
    have e : (fun n => sO s ((x * y) n)) = (fun n => sO s (x n)) * (fun n => sO s (y n)) :=
      funext fun n => integralCharacter_mul s (x n) (y n)
    rw [e, map_mul]

theorem sQ_pow (s : H →* ℤ_[p]ˣ) (x : H) (e : ℕ) : sQ s (x ^ e) = sQ s x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, CharacterSquareKernel.sQ_ker s (map_one s)]
  | succ e ih => rw [pow_succ, CharacterSquareKernel.sQ_mul, ih, pow_succ]

theorem sQ_inj {s : H →* ℤ_[p]ˣ} {x : H} (h : sQ s x = 1) : s x = 1 := by
  unfold sQ at h
  rw [← map_one (algebraMap ℚ_[p] (Ql p))] at h
  have h2 := (algebraMap ℚ_[p] (Ql p)).injective h
  exact Units.ext (PadicInt.ext (by simpa using h2))

theorem sU_toHomUnits_pow_ne_one {ψ : (ℕ → Ol p) →+* K} (hL : IsUltralimitHom U ψ) {s : H →* ℤ_[p]ˣ} {σ : H} (hs : ∀ e : ℕ, 0 < e → s σ ^ e ≠ 1)
    (e : ℕ) (he : 0 < e) : (sU ψ s).toHomUnits ^ e ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : (ℕ → H) →* Kˣ => ((f (fun _ => σ) : Kˣ) : K)) h
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, MonoidHom.one_apply,
    Units.val_one] at h1
  have h2 : ψ ((fun _ => sO s σ ^ e) - 1) = 0 := by
    rw [map_sub, map_one, ← h1]
    have e2 : (fun _ : ℕ => sO s σ ^ e) = (fun _ : ℕ => sO s σ) ^ e := rfl
    rw [e2, map_pow]; simp [sU]
  have h3 := (hL.1 _).1 h2
  have h4 : ∀ k : ℕ, ‖sQ s σ ^ e - 1‖ ≤ ‖(p : Ql p)‖ ^ k := fun k => by
    obtain ⟨n, hn⟩ := (h3 k).exists
    simpa [coe_integralCharacter] using hn
  have h5 : sQ s σ ^ e - 1 = 0 := by
    by_contra hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) (LocalLiftingRing.norm_l (l := p))
    exact absurd (h4 k) (not_le.2 hk)
  rw [sub_eq_zero, ← sQ_pow] at h5
  exact hs e he (by rw [← map_pow]; exact sQ_inj h5)

end TwistCharacterSequences
end WeightedShifting
end
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UltrafilterTraceSplitting
open TraceSeparationStatements UltrafilterLimitHom TwistCharacterSequences
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]

theorem exists_ultralimit_eq_trace_add_pow_mul_trace (hS : SeqRepH) (hD : Div) (U : Ultrafilter ℕ) [hP : (ultrafilterNullIdeal p U).IsPrime] [CharZero (UltraproductAlgebraicClosure p U)]
    (hcof : (U : Filter ℕ) ≤ Filter.cofinite) (ψ : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U) (hψ : ∀ f, ψ f = ultraproductClass U f) (hL : IsUltralimitHom U ψ)
    (m : ℕ) (s : H →* ℤ_[p]ˣ) (σ : H) (hs : ∀ e : ℕ, 0 < e → s σ ^ e ≠ 1) (Kn : ℕ → ℕ)
    (hK : Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop) (En : ℕ → Cf p) (tn : ∀ n, ℕ → H → OE (En n))
    (hId : ∀ n, ∀ i ≤ 2 * m + 1, IdN (2 * m) (Kn n) (tn n i))
    (hrel : ∀ n, ∀ i ≤ 2 * m + 1, ∀ g, Cg p (Kn n) ((1 - sQ s g) * ((tn n 0 g : Ql p) - tn n i g))
      ((1 - sQ s g ^ i) * ((tn n 0 g : Ql p) - tn n 1 g))) :
    ∃ (a b : ℕ) (A : (ℕ → H) →* Matrix (Fin a) (Fin a) (UltraproductAlgebraicClosure p U)) (B : (ℕ → H) →* Matrix (Fin b) (Fin b) (UltraproductAlgebraicClosure p U)),
      a + b = 2 * m ∧ ∀ i ≤ 2 * m + 1, ∀ γ : ℕ → H,
        ψ (fun n => integersInclusion (En n) (tn n i (γ n))) = (A γ).trace + sU ψ s γ ^ i * (B γ).trace := by
  have hR : ∀ i, ∃ ρ : (ℕ → H) →* Matrix (Fin (2 * m)) (Fin (2 * m)) (UltraproductAlgebraicClosure p U), AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ ∧
      ∀ γ, (ρ γ).trace = ψ (fun n => integersInclusion (En n) (tn n (min i (2 * m + 1)) (γ n))) := by
    intro i
    obtain ⟨ρ, h1, h2⟩ := hS p U H (2 * m) (fun n g => integersInclusion (En n) (tn n (min i (2 * m + 1)) g)) Kn hP hcof hK
      (fun Q hQ => Filter.Eventually.of_forall fun n =>
        seq_id (2 * m) (Kn n) n _ (hId n _ (min_le_right _ _)) Q hQ)
    exact ⟨ρ, h1, fun γ => by rw [h2 γ, hψ]; rfl⟩
  choose R hSS hR using hR
  have hRi : ∀ i ≤ 2 * m + 1, ∀ γ, (R i γ).trace = ψ (fun n => integersInclusion (En n) (tn n i (γ n))) := by
    intro i hi γ; rw [hR, min_eq_left hi]
  obtain ⟨a, b, A, B, hab, hA, hB, htr, -⟩ := hD (UltraproductAlgebraicClosure p U) (ℕ → H) (2 * m) (sU ψ s).toHomUnits R
    (sU_toHomUnits_pow_ne_one hL hs) (fun i _ => hSS i) (fun i hi γ => by
      rw [hRi 0 (by omega) γ, hRi i hi γ, hRi 1 (by omega) γ, MonoidHom.coe_toHomUnits]
      have e : ∀ j : ℕ, sU ψ s γ ^ j = ψ ((fun n => sO s (γ n)) ^ j) := fun j => by rw [map_pow]; rfl
      rw [e i, ← pow_one (sU ψ s γ), e 1, ← map_one ψ, ← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
      refine eq_of hL _ _ fun k => ?_
      filter_upwards [hK.eventually_ge_atTop k] with n hn
      refine CharacterSquareKernel.qmono ?_ hn
      have := hrel n i hi (γ n)
      simpa [coe_integralCharacter, integersInclusion] using this)
  refine ⟨a, b, A, B, hab, fun i hi γ => ?_⟩
  rw [← hRi i hi γ, htr i hi γ, MonoidHom.coe_toHomUnits]

end UltrafilterTraceSplitting
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharacterNoncongruenceNorm
open TraceSeparationStatements UltrafilterLimitHom
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_pi (Mf : Matrix ι ι (ℕ → Ol p)) (n : ℕ) : Mf.det n = (Matrix.of fun i j => Mf i j n).det := by
  rw [show Mf.det n = Pi.evalRingHom (fun _ => Ol p) n Mf.det from rfl, RingHom.map_det]; rfl

theorem det_coe (M : Matrix ι ι (Ol p)) :
    ((M.det : Ol p) : Ql p) = (Matrix.of fun i j => ((M i j : Ol p) : Ql p)).det := by
  rw [show ((M.det : Ol p) : Ql p) = (Ol p).subtype M.det from rfl, RingHom.map_det]; rfl

theorem adj_coe (M : Matrix ι ι (Ol p)) (k l : ι) :
    ((M.adjugate k l : Ol p) : Ql p) = (Matrix.of fun i j => ((M i j : Ol p) : Ql p)).adjugate k l := by
  exact congrFun (congrFun (RingHom.map_adjugate (Ol p).subtype M) k) l

variable {H : Type} [Group H]

theorem det_gram_mul_ext_eq_sum_adjugate (f : H → Ql p) (σ : H) (g : ι → H) (x : H) (hdet : (gram f σ g).det ≠ 0) :
    (gram f σ g).det * ext f σ g x = ∑ k, ∑ l, f (x * (σ * g k)) * (gram f σ g).adjugate k l * f (σ * g l) := by
  unfold ext
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have := mul_inv_cancel₀ hdet
  linear_combination (f (x * (σ * g k)) * (gram f σ g).adjugate k l * f (σ * g l)) * this

theorem not_inW_one (c : ℕ) (s : H →* ℤ_[p]ˣ) : ¬ IsNotCongruentOneModPow c s (1 : H) := by
  unfold IsNotCongruentOneModPow Cg
  rw [CharacterSquareKernel.sQ_ker s (map_one s), sub_self, norm_zero]
  exact not_not.2 (pow_nonneg (norm_nonneg _) _)

theorem norm_prime_pow_le_norm_character_sub_one {c : ℕ} {s : H →* ℤ_[p]ˣ} {x : H} (hx : IsNotCongruentOneModPow c s x) :
    ‖(p : Ql p)‖ ^ (c + 1) ≤ ‖sQ s x - 1‖ := le_of_lt (not_le.1 hx)

theorem character_sub_one_ne_zero {c : ℕ} {s : H →* ℤ_[p]ˣ} {x : H} (hx : IsNotCongruentOneModPow c s x) : sQ s x - 1 ≠ 0 := fun h => by
  have := norm_prime_pow_le_norm_character_sub_one hx
  rw [h, norm_zero] at this
  exact absurd this (not_le.2 (pow_pos norm_p_pos _))

end CharacterNoncongruenceNorm
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramCoercion
open TraceSeparationStatements UltrafilterLimitHom GramNonvanishing CharacterNoncongruenceNorm
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ}
variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

theorem gram_coe {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} (hσ2 : IsNotCongruentOneModPow c s (σ * σ))
    (hg : ∀ k, s (g k) = 1) (f : H → Ql p) (a : H → Ol p) (ha : ∀ x, a x = toL (auxiliaryFullCondition c s σ g f x))
    (hin : ∀ x, auxiliaryFullCondition c s σ g f x ∈ Ol p) :
    (Matrix.of fun i j => (((gN (fun _ => a) σ g 0) i j : Ol p) : Ql p)) = gram f σ g := by
  ext l k
  simp only [Matrix.of_apply, gN, gram]
  rw [ha, coe_toIntegral_of_mem (hin _), TraceSeparationAssembly.ful_eq_of_inW (weightHypotheses_sigma_mul_sigma hσ2 hg l k)]

theorem traceReproducingHypotheses_of_trace_eq (hL : IsUltralimitHom U ψ) {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g : Fin m × Fin m → H} {E : Cf p}
    (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (a₀ M : ℕ) (hM : a₀ < M) (hG : GramDetValuationLe R' a₀ g)
    (hσ : IsNotCongruentOneModPow c s σ) (hσ2 : IsNotCongruentOneModPow c s (σ * σ)) (hg : ∀ k, s (g k) = 1) (f : ℕ → H → Ql p) (a : ℕ → H → Ol p)
    (ha : ∀ n x, a n x = toL (auxiliaryFullCondition c s σ g (f n) x)) {d : ℕ} (A : (ℕ → H) →* Matrix (Fin d) (Fin d) K)
    (hin : ∀ᶠ n in (U : Filter ℕ), ∀ x, auxiliaryFullCondition c s σ g (f n) x ∈ Ol p)
    (hWf : ∀ᶠ n in (U : Filter ℕ), ∀ x, IsNotCongruentOneModPow c s x → Cg p M (f n x) (((R' x).trace : OE E) : Ql p))
    (hon : ∀ γ : ℕ → H, (∀ᶠ n in (U : Filter ℕ), IsNotCongruentOneModPow c s (γ n)) → (A γ).trace = ψ (fun n => a n (γ n))) :
    TraceReproducingHypotheses U ψ c s σ g a₀ a A := by
  have hnrm : ∀ᶠ n in (U : Filter ℕ), ‖(p : Ql p)‖ ^ a₀ ≤ ‖(gram (f n) σ g).det‖ := by
    filter_upwards [hin, hWf] with n hn hw
    refine TranslatedGramNorm.gram_norm R' σ a₀ M g hG hM (f n) fun l k => ⟨?_, hw _ (weightHypotheses_sigma_mul_sigma hσ2 hg l k)⟩
    have := hn (σ * g l * (σ * g k))
    rwa [TraceSeparationAssembly.ful_eq_of_inW (weightHypotheses_sigma_mul_sigma hσ2 hg l k)] at this
  refine ⟨hon, ?_, ?_⟩
  · filter_upwards [hin, hnrm] with n hn hd
    rw [det_coe, show gN a σ g n = gN (fun _ => a n) σ g 0 from rfl, gram_coe hσ2 hg (f n) (a n) (ha n) hn]
    exact hd
  · filter_upwards [hin, hnrm] with n hn hd x hx
    have hne : (gram (f n) σ g).det ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hd
      exact absurd hd (not_le.2 (pow_pos norm_p_pos _))
    have hc := gram_coe hσ2 hg (f n) (a n) (ha n) hn
    apply Subtype.ext
    push_cast
    rw [show gN a σ g n = gN (fun _ => a n) σ g 0 from rfl, det_coe, hc]
    simp only [adj_coe, hc, ha, coe_toIntegral_of_mem (hn _)]
    rw [TraceSeparationAssembly.ful_eq_ext_of_not_inW hx, det_gram_mul_ext_eq_sum_adjugate (f n) σ g x hne]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [TraceSeparationAssembly.ful_eq_of_inW ((CharacterSquareKernel.sqA_holds p H c s σ hσ).2.1 x (g k) hx (hg k)), TraceSeparationAssembly.ful_eq_of_inW (inW_mul_of_character_eq_one hσ hg l)]

end GramCoercion
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UltrafilterTraceIdentification
open TraceSeparationStatements UltrafilterLimitHom TwistCharacterSequences CharacterNoncongruenceNorm
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ}
variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

theorem trace_eq_ultralimit_and_trace_eq_ultralimit (hL : IsUltralimitHom U ψ) {c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H} {g₁ g₂ : Fin m × Fin m → H}
    (En : ℕ → Cf p) (tn : ∀ n, ℕ → H → OE (En n)) (a b : ℕ → H → Ol p)
    (ha : ∀ n x, a n x = toL (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s (tn n)) x)) (hb : ∀ n x, b n x = toL (auxiliaryFullCondition c s σ g₂ (bW s (tn n)) x))
    (hina : ∀ᶠ n in (U : Filter ℕ), ∀ x, auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s (tn n)) x ∈ Ol p)
    (hinb : ∀ᶠ n in (U : Filter ℕ), ∀ x, auxiliaryFullCondition c s σ g₂ (bW s (tn n)) x ∈ Ol p) {a' b' : ℕ}
    (A : (ℕ → H) →* Matrix (Fin a') (Fin a') K) (B : (ℕ → H) →* Matrix (Fin b') (Fin b') K)
    (hdiv : ∀ i ≤ 1, ∀ γ : ℕ → H, ψ (fun n => integersInclusion (En n) (tn n i (γ n))) = (A γ).trace + sU ψ s γ ^ i * (B γ).trace)
    (γ : ℕ → H) (hγ : ∀ᶠ n in (U : Filter ℕ), IsNotCongruentOneModPow c s (γ n)) :
    (B γ).trace = ψ (fun n => a n (γ n)) ∧ (A γ).trace = ψ (fun n => b n (γ n)) := by
  have h0 := hdiv 0 (by omega) γ
  have h1 := hdiv 1 (by omega) γ
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1
  have hS : sU ψ s γ - 1 = ψ ((fun n => sO s (γ n)) - 1) := by rw [map_sub, map_one]; rfl
  have hne : sU ψ s γ - 1 ≠ 0 := by
    rw [hS]
    refine ne_of hL _ (c + 1) ?_
    filter_upwards [hγ] with n hn
    have := norm_prime_pow_le_norm_character_sub_one hn
    simpa [coe_integralCharacter] using this
  have key : ψ (fun n => integersInclusion (En n) (tn n 1 (γ n))) - ψ (fun n => integersInclusion (En n) (tn n 0 (γ n))) =
      (sU ψ s γ - 1) * ψ (fun n => a n (γ n)) := by
    rw [hS, ← map_sub, ← map_mul]
    refine eq_of_ev hL _ _ ?_
    filter_upwards [hina, hγ] with n hn hw
    apply Subtype.ext
    have e : ((a n (γ n) : Ol p) : Ql p) = traceDifferenceQuotient s (tn n) (γ n) := by
      rw [ha, coe_toIntegral_of_mem (hn _), TraceSeparationAssembly.ful_eq_of_inW hw]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
    push_cast
    rw [e, coe_integralCharacter, traceDifferenceQuotient, mul_div_cancel₀ _ (character_sub_one_ne_zero hw)]
    rfl
  have hB : (B γ).trace = ψ (fun n => a n (γ n)) := by
    apply mul_left_cancel₀ hne
    rw [← key, h1, h0]; ring
  refine ⟨hB, ?_⟩
  have e2 : (A γ).trace = ψ (fun n => integersInclusion (En n) (tn n 0 (γ n))) - ψ (fun n => a n (γ n)) := by
    rw [h0, hB]; ring
  rw [e2, ← map_sub]
  refine eq_of_ev hL _ _ ?_
  filter_upwards [hina, hinb, hγ] with n hn hn' hw
  apply Subtype.ext
  simp only [Pi.sub_apply]
  push_cast
  rw [ha, hb, coe_toIntegral_of_mem (hn _), coe_toIntegral_of_mem (hn' _), TraceSeparationAssembly.ful_eq_of_inW hw, TraceSeparationAssembly.ful_eq_of_inW hw, bW]
  rfl

end UltrafilterTraceIdentification
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MinorVanishingCongruence
open TraceSeparationStatements UltrafilterLimitHom CharacterNoncongruenceNorm
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ}
variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

theorem clauses (hGD : GramDim) (hL : IsUltralimitHom U ψ) (a : ℕ → H → Ol p) (B : (ℕ → H) →* Matrix (Fin m) (Fin m) K)
    (hB : ∀ γ : ℕ → H, (B γ).trace = ψ (fun n => a n (γ n))) (K'' : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), (∀ x y, Cg p K'' (a n (x * y)) (a n (y * x))) ∧ Cg p K'' (a n 1) m ∧
      ∀ x y : Fin (m ^ 2 + 1) → H, Cg p K'' (Matrix.of fun i j => ((a n (x i * y j) : Ol p) : Ql p)).det 0 := by
  have c1 := los hL (fun _ => H × H) (fun n z => a n (z.1 * z.2)) (fun n z => a n (z.2 * z.1))
    (fun _ => ⟨(1, 1)⟩) (fun γ => by
      have e1 := hB ((fun n => (γ n).1) * fun n => (γ n).2)
      have e2 := hB ((fun n => (γ n).2) * fun n => (γ n).1)
      rw [show (fun n => a n ((γ n).1 * (γ n).2)) = fun n => a n (((fun n => (γ n).1) * fun n => (γ n).2) n) from rfl,
        show (fun n => a n ((γ n).2 * (γ n).1)) = fun n => a n (((fun n => (γ n).2) * fun n => (γ n).1) n) from rfl,
        ← e1, ← e2, map_mul, map_mul, Matrix.trace_mul_comm]) K''
  have c2 := los hL (fun _ => Unit) (fun n _ => a n 1) (fun _ _ => ((m : ℕ) : Ol p)) (fun _ => ⟨()⟩) (fun γ => by
      have e1 := hB 1
      rw [map_one, Matrix.trace_one, Fintype.card_fin] at e1
      rw [show (fun n => a n 1) = fun n => a n ((1 : ℕ → H) n) from rfl, ← e1,
        show (fun _ : ℕ => ((m : ℕ) : Ol p)) = ((m : ℕ) : ℕ → Ol p) from funext fun n => by simp, map_natCast]) K''
  have c3 := los hL (fun _ => (Fin (m ^ 2 + 1) → H) × (Fin (m ^ 2 + 1) → H))
    (fun n z => (Matrix.of fun i j => a n (z.1 i * z.2 j)).det) (fun _ _ => 0) (fun _ => ⟨(fun _ => 1, fun _ => 1)⟩)
    (fun γ => by
      have e1 : (fun n => (Matrix.of fun i j => a n ((γ n).1 i * (γ n).2 j)).det) =
          (Matrix.of fun i j => fun n => a n ((γ n).1 i * (γ n).2 j)).det := funext fun n => by rw [det_pi]; rfl
      have e2 : ψ.mapMatrix (Matrix.of fun i j => fun n => a n ((γ n).1 i * (γ n).2 j)) =
          Matrix.of fun i j => (B ((fun n => (γ n).1 i) * fun n => (γ n).2 j)).trace := by
        ext i j; exact (hB _).symm
      rw [e1, RingHom.map_det, e2, (hGD K (ℕ → H) m (fun _ => 1) (fun _ => 1)).2.2.2 B]
      exact (map_zero ψ).symm) K''
  filter_upwards [c1, c2, c3] with n h1 h2 h3
  refine ⟨fun x y => h1 (x, y), by simpa using h2 (), fun x y => ?_⟩
  have := h3 (x, y)
  rw [det_coe] at this
  simpa using this

end MinorVanishingCongruence
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open TraceSeparationStatements UltrafilterLimitHom GramNonvanishing CharacterNoncongruenceNorm

theorem ultralimitSeparationAlongUltrafilter_of (hS : SeqRepH) (hU : UltraO) (hD : Div) (hW : TraceSeparationStatements.TraceSeparationOnNoncongruentSet) (hX : TraceSeparationStatements.TraceGramExtension) (hL : LosUniformVanishing)
    (hG : GramDim) : UltrafilterSeparation.UltralimitSeparationAlongUltrafilter := by
  intro p _ m a₀ hm
  obtain ⟨d, hd⟩ := hX p m a₀ hm
  refine ⟨d + a₀ + 1, fun H _ c E s σ R' R₂ g₁ g₂ hs hσ hσ2 hg G1 G2 M hM U hcof Kn En tn hK hE hH K'' => ?_⟩
  have hP := (hU p U hcof).2.1
  obtain ⟨ψ, hψ, hLim, hc⟩ := exists_isUltralimitHom (p := p) hL U hcof
  have := hc
  have hWn : ∀ᶠ n in (U : Filter ℕ), ∀ g, IsNotCongruentOneModPow c s g → traceDifferenceQuotient s (tn n) g ∈ OE (En n) ∧ bW s (tn n) g ∈ OE (En n) ∧
      Cg p M (traceDifferenceQuotient s (tn n) g) (((R' g).trace : OE E) : Ql p) ∧ Cg p M (bW s (tn n) g) (((R₂ g).trace : OE E) : Ql p) ∧
      ∀ i ≤ 2 * m + 1, Cg p (Kn n - c) (tn n i g) (bW s (tn n) g + sQ s g ^ i * traceDifferenceQuotient s (tn n) g) := by
    filter_upwards [hK.eventually_ge_atTop (M + c)] with n hn
    exact (hW p H m c E s R' R₂ M (Kn n) (En n) (hE n) hn (tn n) (hH n).2.1 (hH n).2.2).1
  have hina : ∀ᶠ n in (U : Filter ℕ), ∀ x, auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s (tn n)) x ∈ Ol p := by
    filter_upwards [hWn] with n hn x
    by_cases hx : IsNotCongruentOneModPow c s x
    · rw [TraceSeparationAssembly.ful_eq_of_inW hx]; exact mem_padicClosureIntegers_of_mem_integers (hn x hx).1
    · rw [TraceSeparationAssembly.ful_eq_ext_of_not_inW hx]
      exact mem_padicClosureIntegers_of_mem_integers ((hd H c E s σ R' g₁ hσ hσ2 (fun k => (hg k).1) G1 M 0 (En n) (hE n) (by omega) (traceDifferenceQuotient s (tn n))
        fun y hy => ⟨(hn y hy).1, (hn y hy).2.2.1⟩).1 x hx).1
  have hinb : ∀ᶠ n in (U : Filter ℕ), ∀ x, auxiliaryFullCondition c s σ g₂ (bW s (tn n)) x ∈ Ol p := by
    filter_upwards [hWn] with n hn x
    by_cases hx : IsNotCongruentOneModPow c s x
    · rw [TraceSeparationAssembly.ful_eq_of_inW hx]; exact mem_padicClosureIntegers_of_mem_integers (hn x hx).2.1
    · rw [TraceSeparationAssembly.ful_eq_ext_of_not_inW hx]
      exact mem_padicClosureIntegers_of_mem_integers ((hd H c E s σ R₂ g₂ hσ hσ2 (fun k => (hg k).2) G2 M 0 (En n) (hE n) (by omega) (bW s (tn n))
        fun y hy => ⟨(hn y hy).2.1, (hn y hy).2.2.2.1⟩).1 x hx).1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → H → Ol p, ∀ n x, a n x = toL (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s (tn n)) x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → H → Ol p, ∀ n x, b n x = toL (auxiliaryFullCondition c s σ g₂ (bW s (tn n)) x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨a', b', A, B, hab, hdiv⟩ := UltrafilterTraceSplitting.exists_ultralimit_eq_trace_add_pow_mul_trace hS hD U hcof ψ hψ hLim m s σ hs Kn hK En tn
    (fun n => (hH n).1) (fun n => (hH n).2.1)
  have hon := fun γ hγ => UltrafilterTraceIdentification.trace_eq_ultralimit_and_trace_eq_ultralimit hLim En tn a b ha hb hina hinb A B (fun i hi γ => hdiv i (by omega) γ) γ hγ
  have sA := GramCoercion.traceReproducingHypotheses_of_trace_eq hLim R' a₀ M (by omega) G1 hσ hσ2 (fun k => (hg k).1) (fun n => traceDifferenceQuotient s (tn n)) a ha B
    hina (by filter_upwards [hWn] with n hn x hx; exact (hn x hx).2.2.1) fun γ hγ => (hon γ hγ).1
  have sB := GramCoercion.traceReproducingHypotheses_of_trace_eq hLim R₂ a₀ M (by omega) G2 hσ hσ2 (fun k => (hg k).2) (fun n => bW s (tn n)) b hb A
    hinb (by filter_upwards [hWn] with n hn x hx; exact (hn x hx).2.2.2.1) fun γ hγ => (hon γ hγ).2
  have d1 := (hG (UltraproductAlgebraicClosure p U) (ℕ → H) m (fun k _ => σ * g₁ k) (fun k _ => σ * g₁ k)).2.1 _ B
    (gram_ne hLim sA hσ2 fun k => (hg k).1)
  have d2 := (hG (UltraproductAlgebraicClosure p U) (ℕ → H) m (fun k _ => σ * g₂ k) (fun k _ => σ * g₂ k)).2.1 _ A
    (gram_ne hLim sB hσ2 fun k => (hg k).2)
  obtain rfl : a' = m := by omega
  obtain rfl : b' = a' := by omega
  have allA := GramSideCondition.side_all hG hLim sA hσ hσ2 fun k => (hg k).1
  have allB := GramSideCondition.side_all hG hLim sB hσ hσ2 fun k => (hg k).2
  have cA := MinorVanishingCongruence.clauses hG hLim a B allA K''
  have cB := MinorVanishingCongruence.clauses hG hLim b A allB K''
  have c7 : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ Finset.range (2 * b' + 2), ∀ x : {g // ¬ IsNotCongruentOneModPow c s g},
      Cg p K'' (integersInclusion (En n) (tn n i x)) (b n x + sO s x ^ i * a n x) :=
    (Filter.eventually_all_finset _).2 fun i hi => los hLim (fun _ => {g // ¬ IsNotCongruentOneModPow c s g})
      (fun n x => integersInclusion (En n) (tn n i x)) (fun n x => b n x + sO s x ^ i * a n x)
      (fun _ => ⟨⟨1, not_inW_one c s⟩⟩) (fun γ => by
        refine (hdiv i (by rw [Finset.mem_range] at hi; omega) (fun n => (γ n).1)).trans ?_
        rw [allA, allB]
        have e : (fun n => b n (γ n).1 + sO s (γ n).1 ^ i * a n (γ n).1) =
            (fun n => b n (γ n).1) + (fun n => sO s (γ n).1) ^ i * (fun n => a n (γ n).1) := rfl
        refine Eq.trans ?_ (congrArg ψ e).symm
        rw [map_add, map_mul, map_pow]; rfl) K''
  filter_upwards [cA, cB, c7, hina, hinb] with n h1 h2 h3 ha' hb'
  have eA : ∀ x, ((a n x : Ol p) : Ql p) = auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s (tn n)) x := fun x => by rw [ha, coe_toIntegral_of_mem (ha' x)]
  have eB : ∀ x, ((b n x : Ol p) : Ql p) = auxiliaryFullCondition c s σ g₂ (bW s (tn n)) x := fun x => by rw [hb, coe_toIntegral_of_mem (hb' x)]
  simp only [eA] at h1
  simp only [eB] at h2
  refine ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, fun i hi g hg => ?_⟩
  have := h3 i (Finset.mem_range.2 (by omega)) ⟨g, hg⟩
  simp only [coe_integralCharacter, eA, eB] at this
  exact this

end WeightedShifting
end
end
section
open scoped Classical
open Matrix
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace GramInverseGenerators
section
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gram_inv (P S G : Matrix ι ι F) (hPS : P * S = 1) (hB : IsUnit (P * G * Pᵀ).det) :
    G * (Pᵀ * (P * G * Pᵀ)⁻¹ * P) = 1 := by
  have hSP : S * P = 1 := mul_eq_one_comm.1 hPS
  have hBB : (P * G * Pᵀ) * (P * G * Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have h1 : S * ((P * G * Pᵀ) * (P * G * Pᵀ)⁻¹) * P = 1 := by rw [hBB, Matrix.mul_one, hSP]
  calc G * (Pᵀ * (P * G * Pᵀ)⁻¹ * P) = (S * P) * (G * (Pᵀ * (P * G * Pᵀ)⁻¹ * P)) := by rw [hSP, Matrix.one_mul]
    _ = S * ((P * G * Pᵀ) * (P * G * Pᵀ)⁻¹) * P := by simp only [Matrix.mul_assoc]
    _ = 1 := h1

theorem adj_eq (G X : Matrix ι ι F) (h : G * X = 1) : G.det • X = G.adjugate := by
  calc G.det • X = (G.adjugate * G) * X := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = G.adjugate := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

theorem rep_lin (P S G : Matrix ι ι F) (hPS : P * S = 1) (hB : IsUnit (P * G * Pᵀ).det) (α β : ι → F) :
    G.det * (((P *ᵥ α) ᵥ* (P * G * Pᵀ)⁻¹) ⬝ᵥ (P *ᵥ β)) = (α ᵥ* G.adjugate) ⬝ᵥ β := by
  rw [← adj_eq G _ (gram_inv P S G hPS hB), ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]

theorem quad_sum (Bi : Matrix ι ι F) (u v : ι → F) : (u ᵥ* Bi) ⬝ᵥ v = ∑ L, (∑ K, u K * Bi K L) * v L := by
  simp [dotProduct, vecMul]

theorem adj_sum (A : Matrix ι ι F) (α β : ι → F) : (α ᵥ* A) ⬝ᵥ β = ∑ k, ∑ l, α l * A l k * β k := by
  simp [dotProduct, vecMul, Finset.sum_mul]

section bound
variable {R : Type} [NormedField R] [IsUltrametricDist R]

theorem mul_entry_bd (X Y : Matrix ι ι R) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hX : ∀ i j, ‖X i j‖ ≤ r)
    (hY : ∀ i j, ‖Y i j‖ ≤ s) (i j : ι) : ‖(X * Y) i j‖ ≤ r * s := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) hr

end bound
end

section
open GramInverseGenerators
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_bd {R : Type} [NormedField R] [IsUltrametricDist R] (A : Matrix ι ι R) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, norm_neg]

theorem adj_bd {R : Type} [NormedField R] [IsUltrametricDist R] (A : Matrix ι ι R) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (i j : ι) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]; apply det_bd; intro k l
  rw [Matrix.updateRow_apply]; split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA k l

variable {p : ℕ} [Fact p.Prime] {E' : Cf p}

def integralMatrix (X : Matrix ι ι E') (hX : ∀ i j, ‖X i j‖ ≤ 1) : Matrix ι ι (Ol p) :=
  Matrix.of fun i j => ⟨(X i j : Ql p), (IntegerNormCongruence.mem_closureIntegers_iff_norm_le_one _).2 (hX i j)⟩

theorem coe_det_integralMatrix (X : Matrix ι ι E') (hX : ∀ i j, ‖X i j‖ ≤ 1) :
    (((integralMatrix X hX).det : Ol p) : Ql p) = ((X.det : E') : Ql p) := by
  have e : (Ol p).subtype.mapMatrix (integralMatrix X hX) = (algebraMap E' (Ql p)).mapMatrix X := by ext i j; rfl
  calc (((integralMatrix X hX).det : Ol p) : Ql p) = (Ol p).subtype (integralMatrix X hX).det := rfl
    _ = ((Ol p).subtype.mapMatrix (integralMatrix X hX)).det := RingHom.map_det _ _
    _ = ((algebraMap E' (Ql p)).mapMatrix X).det := by rw [e]
    _ = algebraMap E' (Ql p) X.det := (RingHom.map_det _ _).symm
    _ = ((X.det : E') : Ql p) := rfl

theorem sub_bd {x y : E'} {e : ℝ} (hy : ‖y‖ ≤ 1) (he : e ≤ 1) (h : ‖x - y‖ ≤ e) : ‖x‖ ≤ 1 := by
  have : x = (x - y) + y := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans he) hy)

theorem inv_close (B T : Matrix ι ι E') (hT : T * T = 1) (hT1 : ∀ i j, ‖T i j‖ ≤ 1) (k : ℕ) (hk : 1 ≤ k)
    (hBT : ∀ i j, ‖B i j - T i j‖ ≤ ‖(p : Ql p)‖ ^ k) :
    IsUnit B.det ∧ (∀ i j, ‖B⁻¹ i j‖ ≤ 1) ∧ ∀ i j, ‖B⁻¹ i j - T i j‖ ≤ ‖(p : Ql p)‖ ^ k := by
  have ht1 : ‖(p : Ql p)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) IntegerNormCongruence.norm_p_lt_one.le
  have htk : ‖(p : Ql p)‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) IntegerNormCongruence.norm_p_lt_one (by omega)
  have hB1 : ∀ i j, ‖B i j‖ ≤ 1 := fun i j => sub_bd (hT1 i j) ht1 (hBT i j)
  have hd := IntegerNormCongruence.cg_det k (integralMatrix B hB1) (integralMatrix T hT1) (fun i j => hBT i j)
  rw [Cg, coe_det_integralMatrix, coe_det_integralMatrix] at hd
  have hTd : ‖T.det‖ = 1 := by
    have h2 : ‖T.det‖ * ‖T.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, hT, Matrix.det_one, norm_one]
    nlinarith [norm_nonneg T.det, det_bd T hT1]
  have hBd : ‖B.det‖ = 1 := by
    refine le_antisymm (det_bd B hB1) ?_
    have := IsUltrametricDist.norm_add_le_max B.det (T.det - B.det)
    rw [add_sub_cancel, hTd, norm_sub_rev] at this
    have h3 : ‖B.det - T.det‖ < 1 := lt_of_le_of_lt hd htk
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 h3)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hBd
  have hinv1 : ∀ i j, ‖B⁻¹ i j‖ ≤ 1 := fun i j => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv, hBd, inv_one,
      one_mul]
    exact adj_bd B hB1 i j
  refine ⟨hu, hinv1, fun i j => ?_⟩
  have e : B⁻¹ - T = B⁻¹ * (T - B) * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hT, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul]
  have := mul_entry_bd (r := 1 * ‖(p : Ql p)‖ ^ k) (s := 1) (B⁻¹ * (T - B)) T (by positivity) zero_le_one
    (mul_entry_bd (r := 1) (s := ‖(p : Ql p)‖ ^ k) B⁻¹ (T - B) zero_le_one (by positivity) hinv1 (fun i j => by
      rw [Matrix.sub_apply, norm_sub_rev]; exact hBT i j)) hT1 i j
  rw [← e, one_mul, mul_one, Matrix.sub_apply] at this
  exact this
end

section
variable {A : Type} [CommRing A] {m : ℕ}

def matrixCoordinates (X : Matrix (Fin m) (Fin m) A) : Fin m × Fin m → A := fun I => X I.1 I.2
def matrixOfCoordinates (V : Fin m × Fin m → A) : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => V (i, j)

theorem vec_unvec (V : Fin m × Fin m → A) : matrixCoordinates (matrixOfCoordinates V) = V := rfl
theorem unvec_vec (X : Matrix (Fin m) (Fin m) A) : matrixOfCoordinates (matrixCoordinates X) = X := rfl

def leftMulStructureMatrix (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (X : Fin m × Fin m → A) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) A := Matrix.of fun L J => ∑ I, X I * s I J L

theorem lmat_map_add (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (X X' : Fin m × Fin m → A) :
    leftMulStructureMatrix s (X + X') = leftMulStructureMatrix s X + leftMulStructureMatrix s X' := by
  ext L J; simp [leftMulStructureMatrix, add_mul, Finset.sum_add_distrib]

theorem lmat_map_smul (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (c : A) (X : Fin m × Fin m → A) :
    leftMulStructureMatrix s (c • X) = c • leftMulStructureMatrix s X := by
  ext L J; simp [leftMulStructureMatrix, Finset.mul_sum, mul_assoc]

def structureConstantMul (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) :
    Matrix (Fin m) (Fin m) A →ₗ[A] Module.End A (Matrix (Fin m) (Fin m) A) :=
  LinearMap.mk₂ A (fun X Y => matrixOfCoordinates (leftMulStructureMatrix s (matrixCoordinates X) *ᵥ matrixCoordinates Y))
    (fun X X' Y => by
      rw [show matrixCoordinates (X + X') = matrixCoordinates X + matrixCoordinates X' from rfl, lmat_map_add, Matrix.add_mulVec]; rfl)
    (fun c X Y => by
      rw [show matrixCoordinates (c • X) = c • matrixCoordinates X from rfl, lmat_map_smul, Matrix.smul_mulVec]; rfl)
    (fun X Y Y' => by rw [show matrixCoordinates (Y + Y') = matrixCoordinates Y + matrixCoordinates Y' from rfl, Matrix.mulVec_add]; rfl)
    (fun c X Y => by rw [show matrixCoordinates (c • Y) = c • matrixCoordinates Y from rfl, Matrix.mulVec_smul]; rfl)

theorem structureConstantMul_apply (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (X Y : Matrix (Fin m) (Fin m) A) :
    structureConstantMul s X Y = matrixOfCoordinates (leftMulStructureMatrix s (matrixCoordinates X) *ᵥ matrixCoordinates Y) := rfl

def qL (q : Matrix (Fin m × Fin m) (Fin m × Fin m) A) : Module.End A (Matrix (Fin m) (Fin m) A) where
  toFun Y := matrixOfCoordinates (q *ᵥ matrixCoordinates Y)
  map_add' Y Y' := by rw [show matrixCoordinates (Y + Y') = matrixCoordinates Y + matrixCoordinates Y' from rfl, Matrix.mulVec_add]; rfl
  map_smul' c Y := by rw [show matrixCoordinates (c • Y) = c • matrixCoordinates Y from rfl, Matrix.mulVec_smul]; rfl

theorem qL_eq_matrixOfCoordinates (q : Matrix (Fin m × Fin m) (Fin m × Fin m) A) (Y : Matrix (Fin m) (Fin m) A) :
    qL q Y = matrixOfCoordinates (q *ᵥ matrixCoordinates Y) := rfl

def coordinateFunctional (l : Fin m × Fin m → A) : Matrix (Fin m) (Fin m) A →ₗ[A] A where
  toFun X := ∑ I, matrixCoordinates X I * l I
  map_add' X X' := by simp [matrixCoordinates, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [matrixCoordinates, Finset.mul_sum, mul_assoc]

theorem coordinateFunctional_apply (l : Fin m × Fin m → A) (X : Matrix (Fin m) (Fin m) A) : coordinateFunctional l X = ∑ I, matrixCoordinates X I * l I := rfl

theorem structureConstantMul_eq_mul (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (Z X W : Fin m × Fin m → A)
    (h : leftMulStructureMatrix s Z = leftMulStructureMatrix s X * leftMulStructureMatrix s W) : structureConstantMul s (matrixOfCoordinates Z) = structureConstantMul s (matrixOfCoordinates X) * structureConstantMul s (matrixOfCoordinates W) := by
  refine LinearMap.ext fun Y => ?_
  rw [Module.End.mul_apply, structureConstantMul_apply, structureConstantMul_apply, structureConstantMul_apply, vec_unvec, vec_unvec, vec_unvec, vec_unvec,
    Matrix.mulVec_mulVec, h]

theorem structureConstantMul_eq_one (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (Z : Fin m × Fin m → A)
    (h : leftMulStructureMatrix s Z = 1) : structureConstantMul s (matrixOfCoordinates Z) = 1 := by
  refine LinearMap.ext fun Y => ?_
  rw [structureConstantMul_apply, vec_unvec, h, Matrix.one_mulVec, unvec_vec]; rfl

theorem qL_mul_lamL_comm (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (q : Matrix (Fin m × Fin m) (Fin m × Fin m) A)
    (X : Fin m × Fin m → A) (h : q * leftMulStructureMatrix s X = leftMulStructureMatrix s X * q) :
    qL q * structureConstantMul s (matrixOfCoordinates X) = structureConstantMul s (matrixOfCoordinates X) * qL q := by
  refine LinearMap.ext fun Y => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, structureConstantMul_apply, structureConstantMul_apply, qL_eq_matrixOfCoordinates, qL_eq_matrixOfCoordinates, vec_unvec, vec_unvec,
    vec_unvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

def matrixUnitOfPair (I : Fin m × Fin m) : Matrix (Fin m) (Fin m) A := Matrix.single I.1 I.2 1

theorem single_one_smul (i j : Fin m) (c : A) : Matrix.single i j c = c • Matrix.single i j (1 : A) := by
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem mc_left (X Y : Matrix (Fin m) (Fin m) A) (i j : Fin m) :
    (X * Y) i j = ∑ I : Fin m × Fin m, X I.1 I.2 * (matrixUnitOfPair I * Y : Matrix (Fin m) (Fin m) A) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [single_one_smul a b (X a b), Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; rfl

theorem mc_right (X Y : Matrix (Fin m) (Fin m) A) (i j : Fin m) :
    (X * Y) i j = ∑ J : Fin m × Fin m, (X * matrixUnitOfPair J : Matrix (Fin m) (Fin m) A) i j * Y J.1 J.2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  rw [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [single_one_smul a b (Y a b), Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem mc_both (X Y : Matrix (Fin m) (Fin m) A) (i j : Fin m) :
    (X * Y) i j = ∑ I : Fin m × Fin m, ∑ J : Fin m × Fin m, X I.1 I.2 * (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) A) i j * Y J.1 J.2 := by
  rw [mc_left]; refine Finset.sum_congr rfl fun I _ => ?_
  rw [mc_right, Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring

theorem structureConstantMul_apply_eq_sum (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A) (X Y : Matrix (Fin m) (Fin m) A)
    (i j : Fin m) : structureConstantMul s X Y i j = ∑ I : Fin m × Fin m, ∑ J : Fin m × Fin m, X I.1 I.2 * s I J (i, j) * Y J.1 J.2 := by
  simp only [structureConstantMul_apply, matrixOfCoordinates, Matrix.of_apply, Matrix.mulVec, dotProduct, leftMulStructureMatrix, matrixCoordinates, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dvd_structureConstantMul_sub_mul (π : A) (s : Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → A)
    (hs : ∀ I J L, π ∣ s I J L - (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) A) L.1 L.2)
    (X Y : Matrix (Fin m) (Fin m) A) (i j : Fin m) : π ∣ structureConstantMul s X Y i j - (X * Y) i j := by
  rw [structureConstantMul_apply_eq_sum, mc_both, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun I _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun J _ => ?_
  rw [show X I.1 I.2 * s I J (i, j) * Y J.1 J.2 - X I.1 I.2 * (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) A) i j * Y J.1 J.2 =
    X I.1 I.2 * (s I J (i, j) - (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) A) i j) * Y J.1 J.2 by ring]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hs I J (i, j)) _) _

theorem dvd_sub_mul_single_apply (π : A) (i₀ : Fin m) (q : Matrix (Fin m × Fin m) (Fin m × Fin m) A)
    (hq : ∀ J L, π ∣ q L J - (matrixUnitOfPair J * matrixUnitOfPair (i₀, i₀) : Matrix (Fin m) (Fin m) A) L.1 L.2)
    (Y : Matrix (Fin m) (Fin m) A) (i j : Fin m) : π ∣ qL q Y i j - (Y * Matrix.single i₀ i₀ 1 : Matrix (Fin m) (Fin m) A) i j := by
  rw [mc_left, qL_eq_matrixOfCoordinates]
  simp only [matrixOfCoordinates, Matrix.of_apply, Matrix.mulVec, dotProduct, matrixCoordinates]
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun J _ => ?_
  rw [show q (i, j) J * Y J.1 J.2 - Y J.1 J.2 * (matrixUnitOfPair J * Matrix.single i₀ i₀ 1 : Matrix (Fin m) (Fin m) A) i j =
    Y J.1 J.2 * (q (i, j) J - (matrixUnitOfPair J * matrixUnitOfPair (i₀, i₀) : Matrix (Fin m) (Fin m) A) i j) by rw [show (matrixUnitOfPair (i₀, i₀) : Matrix (Fin m) (Fin m) A) = Matrix.single i₀ i₀ 1 from rfl]; ring]
  exact Dvd.dvd.mul_left (hq J (i, j)) _
end

end GramInverseGenerators
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace ReproducingData
section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation
variable {p : ℕ} [Fact p.Prime]

structure Dat (p : ℕ) [Fact p.Prime] (m : ℕ) (H : Type) [Group H] where
  E : Cf p
  E' : Cf p
  hE : E ≤ E'
  a₀ : ℕ
  R' : H →* Matrix (Fin m) (Fin m) (OE E)
  g₀ : Fin m × Fin m → H
  c : Fin m → Fin m → Fin m × Fin m → OE E
  a : H → OE E'

def toF (E' : Cf p) : OE E' →+* E' where
  toFun o := ⟨o.1, (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_integersToField {E' : Cf p} (o : OE E') : ((toF E' o : E') : Ql p) = o := rfl

theorem norm_integersToField_le_one {E' : Cf p} (o : OE E') : ‖toF E' o‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2

theorem norm_coe {E' : Cf p} (x : E') : ‖x‖ = ‖(x : Ql p)‖ := rfl

theorem norm_prime_aux (E' : Cf p) : ‖(p : E')‖ = ‖(p : Ql p)‖ := by rw [norm_coe]; push_cast; rfl

variable {m : ℕ} {H : Type} [Group H] (D : Dat p m H)

def elementInExtension (h : H) : D.E' := toF D.E' (D.a h)
def integersToExtensionField : OE D.E →+* D.E' := (toF D.E').comp (NormFunctor.incO D.hE)
def cF (I k : Fin m × Fin m) : D.E' := integersToExtensionField D (D.c I.1 I.2 k)
def qa : D.E' := (p : D.E') ^ D.a₀
def ChangeOfBasisMatrix : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := Matrix.of fun I k => (qa D)⁻¹ * cF D I k
def fv (I : Fin m × Fin m) : MonoidAlgebra D.E' H := ∑ k, ChangeOfBasisMatrix D I k • groupBasisElement (D.g₀ k)
def GroupElementGramMatrix : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := Matrix.of fun k l => elementInExtension D (D.g₀ k * D.g₀ l)
def DualFamilyGramMatrix : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := Matrix.of fun I J => evA (elementInExtension D) (fv D I * fv D J)
def RepresentationOverExtension : H →* Matrix (Fin m) (Fin m) D.E' := (integersToExtensionField D).mapMatrix.toMonoidHom.comp D.R'
def CoordinateMatrix₄ : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := Matrix.of fun k J => RepresentationOverExtension D (D.g₀ k) J.1 J.2

theorem qa_ne_zero : qa D ≠ 0 := pow_ne_zero _ (by
  intro h; have := congrArg (fun x : D.E' => ‖x‖) h; simp only [norm_prime_aux, norm_zero] at this
  exact (norm_ne_zero_iff.2 LocalLiftingRing.l_ne) this)

theorem integersToExtensionField_prime_pow : integersToExtensionField D ((p : OE D.E) ^ D.a₀) = qa D := by rw [map_pow, map_natCast]; rfl

theorem changeOfBasisMatrix_mul_eq_one (hc : ∀ i j, ∑ k, D.c i j k • D.R' (D.g₀ k) = Matrix.single i j ((p : OE D.E) ^ D.a₀)) :
    ChangeOfBasisMatrix D * CoordinateMatrix₄ D = 1 := by
  ext I J
  have h := congrArg (fun X => integersToExtensionField D (X J.1 J.2)) (hc I.1 I.2)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h
  rw [Matrix.mul_apply]
  have e : ∑ k, ChangeOfBasisMatrix D I k * CoordinateMatrix₄ D k J = (qa D)⁻¹ * ∑ k, integersToExtensionField D (D.c I.1 I.2 k) * integersToExtensionField D (D.R' (D.g₀ k) J.1 J.2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ChangeOfBasisMatrix, CoordinateMatrix₄, cF, RepresentationOverExtension, Matrix.of_apply, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply]; ring
  rw [e, h, Matrix.single_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ; simp [integersToExtensionField_prime_pow, inv_mul_cancel₀ (qa_ne_zero D)]
  · have : ¬ (I.1 = J.1 ∧ I.2 = J.2) := fun h' => hIJ (Prod.ext h'.1 h'.2)
    simp [this, hIJ]

theorem dualFamily_mul_dualFamily (I J : Fin m × Fin m) :
    fv D I * fv D J = ∑ k, ∑ l, (ChangeOfBasisMatrix D I k * ChangeOfBasisMatrix D J l) • groupBasisElement (D.g₀ k * D.g₀ l) := by
  rw [fv, fv, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_smul_comm, groupBasisElement_mul]

theorem dualFamilyGramMatrix_eq : DualFamilyGramMatrix D = ChangeOfBasisMatrix D * GroupElementGramMatrix D * (ChangeOfBasisMatrix D)ᵀ := by
  refine Matrix.ext fun I J => ?_
  simp only [DualFamilyGramMatrix, Matrix.of_apply, dualFamily_mul_dualFamily, map_sum, map_smul, evalFunctional_single, smul_eq_mul, one_mul, Matrix.mul_apply,
    Matrix.transpose_apply, GroupElementGramMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] (D : Dat p m H)

def MonoidAlgebraRepHom : MonoidAlgebra D.E' H →ₐ[D.E'] Matrix (Fin m) (Fin m) D.E' := MonoidAlgebra.lift D.E' (Matrix (Fin m) (Fin m) D.E') H (RepresentationOverExtension D)

def MatrixUnit (I : Fin m × Fin m) : Matrix (Fin m) (Fin m) D.E' := Matrix.single I.1 I.2 1

def Tm : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := Matrix.of fun K L => if K.1 = L.2 ∧ K.2 = L.1 then 1 else 0

theorem monoidAlgebraRepHom_groupBasisElement (x : H) : MonoidAlgebraRepHom D (groupBasisElement x) = RepresentationOverExtension D x := by
  simp [MonoidAlgebraRepHom, MonoidAlgebra.lift_single]


theorem Rh_fv_eq_Em (hc : ∀ i j, ∑ k, D.c i j k • D.R' (D.g₀ k) = Matrix.single i j ((p : OE D.E) ^ D.a₀))
    (I : Fin m × Fin m) : MonoidAlgebraRepHom D (fv D I) = MatrixUnit D I := by
  refine Matrix.ext fun i j => ?_
  have h := congrFun (congrFun (changeOfBasisMatrix_mul_eq_one D hc) I) (i, j)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [fv, map_sum, map_smul, monoidAlgebraRepHom_groupBasisElement, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, MatrixUnit,
    Matrix.single_apply]
  rw [show (∑ k, ChangeOfBasisMatrix D I k * RepresentationOverExtension D (D.g₀ k) i j) = ∑ k, ChangeOfBasisMatrix D I k * CoordinateMatrix₄ D k (i, j) from rfl, h]
  by_cases hI : I = (i, j)
  · subst hI; simp
  · have : ¬ (I.1 = i ∧ I.2 = j) := fun h' => hI (Prod.ext h'.1 h'.2)
    simp [hI, this]

theorem tr_em (X : Matrix (Fin m) (Fin m) D.E') (K : Fin m × Fin m) : (X * MatrixUnit D K).trace = X K.2 K.1 := by
  rw [MatrixUnit, Matrix.trace_mul_single]; simp

theorem sum_trace_mul_matrixUnit_mul_swap (X : Matrix (Fin m) (Fin m) D.E') (L : Fin m × Fin m) :
    ∑ K, (X * MatrixUnit D K).trace * Tm D K L = X L.1 L.2 := by
  simp only [tr_em, Tm, Matrix.of_apply]
  rw [Finset.sum_eq_single (L.2, L.1)]
  · simp
  · intro K _ hK
    have : ¬ (K.1 = L.2 ∧ K.2 = L.1) := fun h' => hK (Prod.ext h'.1 h'.2)
    simp [this]
  · simp

theorem swapMatrix_mul_self : Tm D * Tm D = 1 := by
  refine Matrix.ext fun K L => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Tm, Matrix.of_apply]
  rw [Finset.sum_eq_single (K.2, K.1)]
  · by_cases h : K = L
    · subst h; simp
    · have : ¬ (K.1 = L.1 ∧ K.2 = L.2) := fun h' => h (Prod.ext h'.1 h'.2)
      simp [h]; tauto
  · intro J _ hJ
    have : ¬ (K.1 = J.2 ∧ K.2 = J.1) := fun h' => hJ (Prod.ext h'.2.symm h'.1.symm)
    simp [this]
  · simp

theorem norm_swapMatrix_le_one (K L : Fin m × Fin m) : ‖Tm D K L‖ ≤ 1 := by
  simp only [Tm, Matrix.of_apply]; split_ifs <;> simp

theorem em_bd (I : Fin m × Fin m) (i j : Fin m) : ‖MatrixUnit D I i j‖ ≤ 1 := by
  simp only [MatrixUnit, Matrix.single_apply]; split_ifs <;> simp

theorem norm_rep_entry_le_one (x : H) (i j : Fin m) : ‖RepresentationOverExtension D x i j‖ ≤ 1 := norm_integersToField_le_one _
def InvPrimePowWeight : ℝ := ‖(p : Ql p)‖⁻¹ ^ D.a₀

theorem one_le_invPrimePowWeight : 1 ≤ InvPrimePowWeight D := one_le_pow₀ (one_le_inv₀ IntegerNormCongruence.norm_p_pos |>.2 IntegerNormCongruence.norm_p_lt_one.le)

theorem weight_pow_mul_norm_prime_pow (k M : ℕ) (h : k * D.a₀ ≤ M) : InvPrimePowWeight D ^ k * ‖(p : Ql p)‖ ^ M = ‖(p : Ql p)‖ ^ (M - k * D.a₀) := by
  have ht := IntegerNormCongruence.norm_p_pos (p := p)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + k * D.a₀ := ⟨M - k * D.a₀, by omega⟩
  rw [Nat.add_sub_cancel, InvPrimePowWeight, ← pow_mul, pow_add, inv_pow, mul_comm D.a₀ k]
  field_simp

theorem norm_changeOfBasisMatrix_le (I k : Fin m × Fin m) : ‖ChangeOfBasisMatrix D I k‖ ≤ InvPrimePowWeight D := by
  rw [ChangeOfBasisMatrix, Matrix.of_apply, norm_mul, norm_inv, qa, norm_pow, norm_prime_aux, InvPrimePowWeight, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_integersToField_le_one _)

theorem wtB_fv (I : Fin m × Fin m) : CoeffNormBounded (fv D I) (InvPrimePowWeight D) := by
  rw [fv]
  refine wt_sum _ _ (zero_le_one.trans (one_le_invPrimePowWeight D)) fun k _ => ?_
  exact wt_mono (wt_smul _ (ReproducingFormulaEvaluation.wt_groupBasisElement _)) (by rw [mul_one]; exact norm_changeOfBasisMatrix_le D I k)

theorem ev_tr {M : ℕ} (hTr : ∀ g, Cg p M (D.a g) (((D.R' g).trace : OE D.E) : Ql p)) {u : MonoidAlgebra D.E' H}
    {r : ℝ} (hr : 0 ≤ r) (hu : CoeffNormBounded u r) : ‖evA (elementInExtension D) u - (MonoidAlgebraRepHom D u).trace‖ ≤ r * ‖(p : Ql p)‖ ^ M := by
  have := lin_bd (ε := ‖(p : Ql p)‖ ^ M)
    (evA (elementInExtension D) - (Matrix.traceLinearMap (Fin m) D.E' D.E').comp (MonoidAlgebraRepHom D).toLinearMap) (by positivity) hr (fun x => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
        evalFunctional_single, one_mul]
      rw [show MonoidAlgebra.single x (1 : D.E') = groupBasisElement x from rfl, monoidAlgebraRepHom_groupBasisElement]
      have e : (RepresentationOverExtension D x).trace = integersToExtensionField D (D.R' x).trace := by
        simp [RepresentationOverExtension, Matrix.trace, map_sum]
      rw [e]; exact hTr x) hu
  simpa using this

theorem norm_dualFamilyGramMatrix_sub_le {M : ℕ} (hTr : ∀ g, Cg p M (D.a g) (((D.R' g).trace : OE D.E) : Ql p))
    (hc : ∀ i j, ∑ k, D.c i j k • D.R' (D.g₀ k) = Matrix.single i j ((p : OE D.E) ^ D.a₀)) (I J : Fin m × Fin m) :
    ‖DualFamilyGramMatrix D I J - Tm D I J‖ ≤ InvPrimePowWeight D * InvPrimePowWeight D * ‖(p : Ql p)‖ ^ M := by
  have hW := zero_le_one.trans (one_le_invPrimePowWeight D)
  have := ev_tr D hTr (mul_nonneg hW hW) (wt_mul hW hW (wtB_fv D I) (wtB_fv D J))
  rw [show MonoidAlgebraRepHom D (fv D I * fv D J) = MatrixUnit D I * MatrixUnit D J by rw [map_mul, Rh_fv_eq_Em D hc, Rh_fv_eq_Em D hc], tr_em] at this
  simpa [DualFamilyGramMatrix, Tm, MatrixUnit, Matrix.single_apply] using this
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] (D : Dat p m H)

structure Hy (K M : ℕ) : Prop where
  hc : ∀ i j, ∑ k, D.c i j k • D.R' (D.g₀ k) = Matrix.single i j ((p : OE D.E) ^ D.a₀)
  hM : 6 * D.a₀ + 1 ≤ M
  hMK : M ≤ K
  hsym : ∀ x y, Cg p K (D.a (x * y)) (D.a (y * x))
  hTr : ∀ g, Cg p M (D.a g) (((D.R' g).trace : OE D.E) : Ql p)
  hG : GramDetValuationLe D.R' D.a₀ D.g₀
  hrep : ∀ x y : H, Cg p K (((Matrix.of fun k l => D.a (D.g₀ k * D.g₀ l)).det * D.a (x * y) : OE D.E') : Ql p)
    ((∑ k, ∑ l, D.a (x * D.g₀ l) * (Matrix.of fun k l => D.a (D.g₀ k * D.g₀ l)).adjugate l k *
      D.a (D.g₀ k * y) : OE D.E') : Ql p)

def InverseGramMatrix₂ : Matrix (Fin m × Fin m) (Fin m × Fin m) D.E' := (DualFamilyGramMatrix D)⁻¹

variable {D} {K M : ℕ}

theorem bi_facts (hy : Hy D K M) : IsUnit (DualFamilyGramMatrix D).det ∧ (∀ i j, ‖InverseGramMatrix₂ D i j‖ ≤ 1) ∧
    ∀ i j, ‖InverseGramMatrix₂ D i j - Tm D i j‖ ≤ ‖(p : Ql p)‖ ^ (M - 2 * D.a₀) := by
  have hk : 1 ≤ M - 2 * D.a₀ := by have := hy.hM; omega
  exact inv_close (DualFamilyGramMatrix D) (Tm D) (swapMatrix_mul_self D) (norm_swapMatrix_le_one D) _ hk fun i j => by
    have := norm_dualFamilyGramMatrix_sub_le D hy.hTr hy.hc i j
    rwa [← pow_two, weight_pow_mul_norm_prime_pow D 2 M (by have := hy.hM; omega)] at this

theorem psi_true (hy : Hy D K M) {u : MonoidAlgebra D.E' H} {r e : ℝ} (hr : 0 ≤ r) (hu : CoeffNormBounded u r)
    (hR : ∀ i j, ‖MonoidAlgebraRepHom D u i j‖ ≤ 1) (he1 : r * InvPrimePowWeight D * ‖(p : Ql p)‖ ^ M ≤ e)
    (he2 : ‖(p : Ql p)‖ ^ (M - 2 * D.a₀) ≤ e) (L : Fin m × Fin m) :
    ‖gramCoordinates (elementInExtension D) (fv D) (InverseGramMatrix₂ D) u L - MonoidAlgebraRepHom D u L.1 L.2‖ ≤ e := by
  have hW := zero_le_one.trans (one_le_invPrimePowWeight D)
  have he : 0 ≤ e := (by positivity : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ (M - 2 * D.a₀)).trans he2
  obtain ⟨-, hB1, hBT⟩ := bi_facts hy
  rw [gramCoordinates_apply, ← sum_trace_mul_matrixUnit_mul_swap D (MonoidAlgebraRepHom D u) L, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun K _ => ?_
  have e1 := ev_tr D hy.hTr (mul_nonneg hr hW) (wt_mul hr hW hu (wtB_fv D K))
  rw [map_mul (MonoidAlgebraRepHom D), Rh_fv_eq_Em D hy.hc] at e1
  have e2 : ‖(MonoidAlgebraRepHom D u * MatrixUnit D K).trace‖ ≤ 1 := by rw [tr_em]; exact hR _ _
  have : evA (elementInExtension D) (u * fv D K) * InverseGramMatrix₂ D K L - (MonoidAlgebraRepHom D u * MatrixUnit D K).trace * Tm D K L =
      (evA (elementInExtension D) (u * fv D K) - (MonoidAlgebraRepHom D u * MatrixUnit D K).trace) * InverseGramMatrix₂ D K L +
        (MonoidAlgebraRepHom D u * MatrixUnit D K).trace * (InverseGramMatrix₂ D K L - Tm D K L) := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_mul e1 (hB1 K L) (norm_nonneg _) (by positivity)).trans (by nlinarith)
  · rw [norm_mul]; exact (mul_le_mul e2 (hBT K L) (norm_nonneg _) zero_le_one).trans (by linarith)

theorem ge_of_close {x y : Ql p} {s : ℝ} (hy : s ≤ ‖y‖) (h : ‖x - y‖ < s) : s ≤ ‖x‖ := by
  have := IsUltrametricDist.norm_add_le_max x (y - x)
  rw [add_sub_cancel] at this
  rcases le_max_iff.1 (hy.trans this) with h1 | h1
  · exact h1
  · rw [norm_sub_rev] at h1; exact absurd h1 (not_le.2 h)

theorem gm_det (hy : Hy D K M) : ‖(p : Ql p)‖ ^ D.a₀ ≤ ‖(GroupElementGramMatrix D).det‖ := by
  have hA := IntegerNormCongruence.cg_det M (Matrix.of fun k l => integersInclusion D.E' (D.a (D.g₀ k * D.g₀ l)))
    (Matrix.of fun k l => integersInclusion D.E ((D.R' (D.g₀ k * D.g₀ l)).trace)) (fun k l => hy.hTr _)
  have c1 : (((Matrix.of fun k l => integersInclusion D.E' (D.a (D.g₀ k * D.g₀ l))).det : Ol p) : Ql p) =
      ((GroupElementGramMatrix D).det : Ql p) := by
    rw [show (((Matrix.of fun k l => integersInclusion D.E' (D.a (D.g₀ k * D.g₀ l))).det : Ol p) : Ql p) =
      (Ol p).subtype (Matrix.of fun k l => integersInclusion D.E' (D.a (D.g₀ k * D.g₀ l))).det from rfl, RingHom.map_det,
      show ((GroupElementGramMatrix D).det : Ql p) = algebraMap D.E' (Ql p) (GroupElementGramMatrix D).det from rfl, RingHom.map_det]
    congr 1
  have c2 : (((Matrix.of fun k l => integersInclusion D.E ((D.R' (D.g₀ k * D.g₀ l)).trace)).det : Ol p) : Ql p) =
      (Matrix.of fun k l => (((D.R' (D.g₀ k * D.g₀ l)).trace : OE D.E) : Ql p)).det := by
    rw [show (((Matrix.of fun k l => integersInclusion D.E ((D.R' (D.g₀ k * D.g₀ l)).trace)).det : Ol p) : Ql p) =
      (Ol p).subtype (Matrix.of fun k l => integersInclusion D.E ((D.R' (D.g₀ k * D.g₀ l)).trace)).det from rfl, RingHom.map_det]
    congr 1
  rw [Cg, c1, c2] at hA
  have hlt : ‖(p : Ql p)‖ ^ M < ‖(p : Ql p)‖ ^ D.a₀ :=
    pow_lt_pow_right_of_lt_one₀ IntegerNormCongruence.norm_p_pos IntegerNormCongruence.norm_p_lt_one (by have := hy.hM; omega)
  exact ge_of_close hy.hG (lt_of_le_of_lt hA hlt)
end

end ReproducingData
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace ReproducingEvaluationBounds
section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

theorem eval_groupBasisElement_mul_dualFamily (D : Dat p m H) (x : H) (J : Fin m × Fin m) :
    evA (elementInExtension D) (groupBasisElement x * fv D J) = (ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (x * D.g₀ k)) J := by
  rw [fv, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, groupBasisElement_mul, map_smul, evalFunctional_single, smul_eq_mul, one_mul, Matrix.mulVec, dotProduct]

theorem eval_dualFamily_mul_groupBasisElement (D : Dat p m H) (y : H) (J : Fin m × Fin m) :
    evA (elementInExtension D) (fv D J * groupBasisElement y) = (ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (D.g₀ k * y)) J := by
  rw [fv, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, groupBasisElement_mul, map_smul, evalFunctional_single, smul_eq_mul, one_mul, Matrix.mulVec, dotProduct]

theorem ev_rep_form (D : Dat p m H) (x y : H) :
    evA (elementInExtension D) (familyLinearCombination₂ (fv D) (gramCoordinates (elementInExtension D) (fv D) (InverseGramMatrix₂ D) (groupBasisElement x)) * groupBasisElement y) =
      ((ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (x * D.g₀ k)) ᵥ* InverseGramMatrix₂ D) ⬝ᵥ (ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (D.g₀ k * y)) := by
  rw [familyLinearCombination_apply, Finset.sum_mul, map_sum, quad_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, gramCoordinates_apply, eval_dualFamily_mul_groupBasisElement]
  simp only [eval_groupBasisElement_mul_dualFamily]

theorem norm_det_mul_sub_reproducing_le (hy : Hy D K M) (x y : H) :
    ‖(GroupElementGramMatrix D).det * elementInExtension D (x * y) - ∑ k, ∑ l, elementInExtension D (x * D.g₀ l) * (GroupElementGramMatrix D).adjugate l k * elementInExtension D (D.g₀ k * y)‖ ≤
      ‖(p : Ql p)‖ ^ K := by
  have h := hy.hrep x y
  set A := Matrix.of fun k l => D.a (D.g₀ k * D.g₀ l)
  have eG : (toF D.E').mapMatrix A = GroupElementGramMatrix D := Matrix.ext fun k l => rfl
  have eD : toF D.E' A.det = (GroupElementGramMatrix D).det := by rw [RingHom.map_det, eG]
  have eA : ∀ l k, toF D.E' (A.adjugate l k) = (GroupElementGramMatrix D).adjugate l k := fun l k => by
    rw [← eG, ← RingHom.map_adjugate]; rfl
  have h' : ‖toF D.E' (A.det * D.a (x * y)) -
      toF D.E' (∑ k, ∑ l, D.a (x * D.g₀ l) * A.adjugate l k * D.a (D.g₀ k * y))‖ ≤ ‖(p : Ql p)‖ ^ K := h
  simp only [map_mul, map_sum, eD, eA] at h'
  exact h'

theorem norm_reproducing_eval_sub_le (hy : Hy D K M) (x y : H) :
    ‖evA (elementInExtension D) (familyLinearCombination₂ (fv D) (gramCoordinates (elementInExtension D) (fv D) (InverseGramMatrix₂ D) (groupBasisElement x)) * groupBasisElement y) - elementInExtension D (x * y)‖ ≤
      ‖(p : Ql p)‖ ^ K * InvPrimePowWeight D := by
  rw [ev_rep_form]
  have hu : IsUnit (ChangeOfBasisMatrix D * GroupElementGramMatrix D * (ChangeOfBasisMatrix D)ᵀ).det := by rw [← dualFamilyGramMatrix_eq]; exact (bi_facts hy).1
  have hr := rep_lin (ChangeOfBasisMatrix D) (CoordinateMatrix₄ D) (GroupElementGramMatrix D) (changeOfBasisMatrix_mul_eq_one D hy.hc) hu (fun k => elementInExtension D (x * D.g₀ k))
    (fun k => elementInExtension D (D.g₀ k * y))
  rw [adj_sum (GroupElementGramMatrix D).adjugate, ← dualFamilyGramMatrix_eq] at hr
  have h := norm_det_mul_sub_reproducing_le hy x y
  rw [← hr] at h
  rw [show InverseGramMatrix₂ D = (DualFamilyGramMatrix D)⁻¹ from rfl]
  have hd := gm_det hy
  have hpos : 0 < ‖(p : Ql p)‖ ^ D.a₀ := pow_pos IntegerNormCongruence.norm_p_pos _
  have e : (GroupElementGramMatrix D).det * elementInExtension D (x * y) - (GroupElementGramMatrix D).det * (((ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (x * D.g₀ k)) ᵥ* (DualFamilyGramMatrix D)⁻¹) ⬝ᵥ
      (ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (D.g₀ k * y))) = (GroupElementGramMatrix D).det * (elementInExtension D (x * y) - (((ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (x * D.g₀ k)) ᵥ*
      (DualFamilyGramMatrix D)⁻¹) ⬝ᵥ (ChangeOfBasisMatrix D *ᵥ fun k => elementInExtension D (D.g₀ k * y)))) := by ring
  rw [e, norm_mul, norm_sub_rev] at h
  rw [InvPrimePowWeight, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc _ * ‖(p : Ql p)‖ ^ D.a₀ ≤ _ * ‖(GroupElementGramMatrix D).det‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖(GroupElementGramMatrix D).det‖ * _ := mul_comm _ _
    _ ≤ _ := h

theorem core (hy : Hy D K M) : IntegralGramInverseHypotheses (elementInExtension D) (fv D) (InverseGramMatrix₂ D) (InvPrimePowWeight D) (‖(p : Ql p)‖ ^ K * InvPrimePowWeight D) where
  ha h := norm_integersToField_le_one _
  hW := one_le_invPrimePowWeight D
  hδ := mul_nonneg (pow_nonneg (norm_nonneg _) _) (zero_le_one.trans (one_le_invPrimePowWeight D))
  hf := wtB_fv D
  hBi := (bi_facts hy).2.1
  hinv := Matrix.mul_nonsing_inv _ (bi_facts hy).1
  hcyc x y := (hy.hsym x y).trans (le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) (one_le_invPrimePowWeight D))
  hrep := norm_reproducing_eval_sub_le hy
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

abbrev psD (D : Dat p m H) : MonoidAlgebra D.E' H →ₗ[D.E'] (Fin m × Fin m → D.E') := gramCoordinates (elementInExtension D) (fv D) (InverseGramMatrix₂ D)

theorem norm_p_pow_le_of_le {a b : ℕ} (h : a ≤ b) : ‖(p : Ql p)‖ ^ b ≤ ‖(p : Ql p)‖ ^ a :=
  pow_le_pow_of_le_one (norm_nonneg _) IntegerNormCongruence.norm_p_lt_one.le h

theorem norm_prime_pow_le_one₂ (a : ℕ) : ‖(p : Ql p)‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg _) IntegerNormCongruence.norm_p_lt_one.le

theorem int_of_close {x y : D.E'} {e : ℝ} (hy : ‖y‖ ≤ 1) (he : e ≤ 1) (h : ‖x - y‖ ≤ e) : ‖x‖ ≤ 1 :=
  sub_bd hy he h

theorem co_close (hy : Hy D K M) (x : H) (L : Fin m × Fin m) :
    ‖psD D (groupBasisElement x) L - RepresentationOverExtension D x L.1 L.2‖ ≤ ‖(p : Ql p)‖ ^ (M - 3 * D.a₀) := by
  have hM := hy.hM
  rw [← monoidAlgebraRepHom_groupBasisElement D x]
  refine psi_true hy zero_le_one (ReproducingFormulaEvaluation.wt_groupBasisElement x) (fun i j => by rw [monoidAlgebraRepHom_groupBasisElement]; exact norm_rep_entry_le_one D x i j) ?_ ?_ L
  · rw [one_mul, ← pow_one (InvPrimePowWeight D), weight_pow_mul_norm_prime_pow D 1 M (by omega)]; exact norm_p_pow_le_of_le (by omega)
  · exact norm_p_pow_le_of_le (by omega)

theorem em_mul_bd (I J : Fin m × Fin m) (i j : Fin m) : ‖(MatrixUnit D I * MatrixUnit D J) i j‖ ≤ 1 := by
  simpa using mul_entry_bd (MatrixUnit D I) (MatrixUnit D J) zero_le_one zero_le_one (em_bd D I) (em_bd D J) i j

theorem str_close (hy : Hy D K M) (I J L : Fin m × Fin m) :
    ‖psD D (fv D I * fv D J) L - (MatrixUnit D I * MatrixUnit D J) L.1 L.2‖ ≤ ‖(p : Ql p)‖ ^ (M - 3 * D.a₀) := by
  have hM := hy.hM
  have hW := zero_le_one.trans (one_le_invPrimePowWeight D)
  have hR : MonoidAlgebraRepHom D (fv D I * fv D J) = MatrixUnit D I * MatrixUnit D J := by rw [map_mul (MonoidAlgebraRepHom D), Rh_fv_eq_Em D hy.hc, Rh_fv_eq_Em D hy.hc]
  rw [← hR]
  refine psi_true hy (mul_nonneg hW hW) (wt_mul hW hW (wtB_fv D I) (wtB_fv D J))
    (fun i j => by rw [hR]; exact em_mul_bd I J i j) ?_ ?_ L
  · rw [show InvPrimePowWeight D * InvPrimePowWeight D * InvPrimePowWeight D = InvPrimePowWeight D ^ 3 by ring, weight_pow_mul_norm_prime_pow D 3 M (by omega)]
  · exact norm_p_pow_le_of_le (by omega)

theorem tr_em_bd (I : Fin m × Fin m) : ‖(MatrixUnit D I).trace‖ ≤ 1 := by
  rw [Matrix.trace]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => em_bd D I i i

theorem co_int (hy : Hy D K M) (x : H) (L : Fin m × Fin m) : ‖psD D (groupBasisElement x) L‖ ≤ 1 :=
  int_of_close (norm_rep_entry_le_one D x _ _) (norm_prime_pow_le_one₂ _) (co_close hy x L)

theorem str_int (hy : Hy D K M) (I J L : Fin m × Fin m) : ‖psD D (fv D I * fv D J) L‖ ≤ 1 :=
  int_of_close (em_mul_bd I J _ _) (norm_prime_pow_le_one₂ _) (str_close hy I J L)

theorem lam_close (hy : Hy D K M) (I : Fin m × Fin m) :
    ‖evA (elementInExtension D) (fv D I) - (MatrixUnit D I).trace‖ ≤ ‖(p : Ql p)‖ ^ (M - 3 * D.a₀) := by
  have hM := hy.hM
  have := ev_tr D hy.hTr (zero_le_one.trans (one_le_invPrimePowWeight D)) (wtB_fv D I)
  rw [Rh_fv_eq_Em D hy.hc, ← pow_one (InvPrimePowWeight D), weight_pow_mul_norm_prime_pow D 1 M (by omega)] at this
  exact this.trans (norm_p_pow_le_of_le (by omega))

theorem lam_int (hy : Hy D K M) (I : Fin m × Fin m) : ‖evA (elementInExtension D) (fv D I)‖ ≤ 1 :=
  int_of_close (tr_em_bd I) (norm_prime_pow_le_one₂ _) (lam_close hy I)

theorem v_int (hy : Hy D K M) (y : H) (J J' : Fin m × Fin m) :
    ‖psD D (familyLinearCombination₂ (fv D) (psD D (groupBasisElement y)) * fv D J) J'‖ ≤ 1 := by
  rw [← exp_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (co_int hy y I) (norm_nonneg _) (str_int hy I J J')

theorem err_eq (hy : Hy D K M) : InvPrimePowWeight D ^ 5 * (‖(p : Ql p)‖ ^ K * InvPrimePowWeight D) = ‖(p : Ql p)‖ ^ (K - 6 * D.a₀) := by
  have := hy.hM; have := hy.hMK
  rw [← weight_pow_mul_norm_prime_pow D 6 K (by omega)]; ring
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds ReproducingEvaluationBounds GramInverseGenerators
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

def ofF {E' : Cf p} (x : E') (h : ‖x‖ ≤ 1) : OE E' := ⟨(x : Ql p), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨x.2, h⟩⟩

theorem integersToField_ofField {E' : Cf p} (x : E') (h : ‖x‖ ≤ 1) : toF E' (ofF x h) = x := rfl

theorem mk_eq_F {E' : Cf p} {N : ℕ} (o o' : OE E') (h : ‖toF E' o - toF E' o'‖ ≤ ‖(p : Ql p)‖ ^ N) :
    NormFunctor.mkT E' N o = NormFunctor.mkT E' N o' := CongruenceTwistCharacter.mkT_eq o o' h

theorem exp_right' {F : Type} [NormedField F] [IsUltrametricDist F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : H → F} {f : ι → MonoidAlgebra F H} {Bi : Matrix ι ι F} (Y : ι → F) (w : MonoidAlgebra F H) (L : ι) :
    ∑ J, gramCoordinates a f Bi (w * f J) L * Y J = gramCoordinates a f Bi (w * familyLinearCombination₂ f Y) L := by
  rw [← exp_right]; exact Finset.sum_congr rfl fun J _ => mul_comm _ _

theorem exp_left' {F : Type} [NormedField F] [IsUltrametricDist F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : H → F} {f : ι → MonoidAlgebra F H} {Bi : Matrix ι ι F} (X : ι → F) (w : MonoidAlgebra F H) (L : ι) :
    ∑ I, gramCoordinates a f Bi (f I * w) L * X I = gramCoordinates a f Bi (familyLinearCombination₂ f X * w) L := by
  rw [← exp_left]; exact Finset.sum_congr rfl fun J _ => mul_comm _ _

variable (hy : Hy D K M)
include hy

def coO (x : H) (I : Fin m × Fin m) : OE D.E' := ofF (psD D (groupBasisElement x) I) (co_int hy x I)
def stO (I J L : Fin m × Fin m) : OE D.E' := ofF (psD D (fv D I * fv D J) L) (str_int hy I J L)
def integralTraceFunctional (I : Fin m × Fin m) : OE D.E' := ofF (evA (elementInExtension D) (fv D I)) (lam_int hy I)

def sA (I J L : Fin m × Fin m) : FramedDeformation.Trc D.E' (K - 6 * D.a₀) := NormFunctor.mkT D.E' (K - 6 * D.a₀) (stO hy I J L)
def cA (x : H) : Fin m × Fin m → FramedDeformation.Trc D.E' (K - 6 * D.a₀) := fun I => NormFunctor.mkT D.E' (K - 6 * D.a₀) (coO hy x I)
def qA (i₀ : Fin m) : Matrix (Fin m × Fin m) (Fin m × Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀)) :=
  Matrix.of fun L J => sA hy J (i₀, i₀) L

theorem mul_h (x y : H) : leftMulStructureMatrix (sA hy) (cA hy (x * y)) = leftMulStructureMatrix (sA hy) (cA hy x) * leftMulStructureMatrix (sA hy) (cA hy y) := by
  refine Matrix.ext fun L J => ?_
  simp only [leftMulStructureMatrix, Matrix.mul_apply, Matrix.of_apply, cA, sA, ← map_mul, ← map_sum]
  apply mk_eq_F
  simp only [map_sum, map_mul, coO, stO, integersToField_ofField, exp_left]
  rw [Finset.sum_congr rfl fun J' _ => mul_comm _ _, exp_right]
  exact (t_mul (core hy) (v_int hy) x y J L).trans (err_eq hy).le

theorem one_h : leftMulStructureMatrix (sA hy) (cA hy 1) = 1 := by
  refine Matrix.ext fun L J => ?_
  have e : (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀))) L J =
      NormFunctor.mkT D.E' (K - 6 * D.a₀) (if J = L then 1 else 0) := by
    rw [Matrix.one_apply]; split_ifs with h1 h2 h2 <;> simp_all
  simp only [leftMulStructureMatrix, Matrix.of_apply, cA, sA, ← map_mul, ← map_sum, e]
  apply mk_eq_F
  simp only [map_sum, map_mul, coO, stO, integersToField_ofField, exp_left]
  have := (t_one (core hy) J L).trans (err_eq hy).le
  rw [Pi.single_apply] at this
  have e2 : toF D.E' (if J = L then (1 : OE D.E') else 0) = if L = J then 1 else 0 := by
    by_cases h : L = J
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e2]; exact this

theorem commute_leftMulStructureMatrix (i₀ : Fin m) (x : H) : qA hy i₀ * leftMulStructureMatrix (sA hy) (cA hy x) = leftMulStructureMatrix (sA hy) (cA hy x) * qA hy i₀ := by
  refine Matrix.ext fun L J => ?_
  simp only [leftMulStructureMatrix, qA, Matrix.mul_apply, Matrix.of_apply, cA, sA, ← map_mul, ← map_sum]
  apply mk_eq_F
  simp only [map_sum, map_mul, coO, stO, integersToField_ofField, exp_left]
  simp only [exp_right', exp_left']
  exact (norm_psiM_phiM_sub_le (core hy) (fv D (i₀, i₀)) (wtB_fv D _) (v_int hy) (fun J L => str_int hy J _ L) x J L).trans
    (err_eq hy).le

theorem val_h (x : H) : coordinateFunctional (fun I => NormFunctor.mkT D.E' (K - 6 * D.a₀) (integralTraceFunctional hy I)) (matrixOfCoordinates (cA hy x)) =
    NormFunctor.mkT D.E' (K - 6 * D.a₀) (D.a x) := by
  simp only [coordinateFunctional_apply, vec_unvec, cA, ← map_mul, ← map_sum]
  apply mk_eq_F
  simp only [map_sum, map_mul, coO, integralTraceFunctional, integersToField_ofField]
  exact (t_val (core hy) x).trans (err_eq hy).le
end

end ReproducingEvaluationBounds
end WeightedShifting
end
end
