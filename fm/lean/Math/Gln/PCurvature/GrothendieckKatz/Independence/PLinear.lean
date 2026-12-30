import Gln.PCurvature.GrothendieckKatz.Independence.Basic
import Gln.PCurvature.GrothendieckKatz.Galois.Contains

noncomputable section

open MvPolynomial

namespace GrothendieckKatz.Independence

open Contains (multiples mem_multiples mul_mem_multiples)

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

section Symbols

variable (D : Derivation k L L) (x : Fin d → L)

def symbolStep : MvPolynomial (Fin d) L →+ MvPolynomial (Fin d) L :=
  AddMonoidHom.mk'
    (fun P => AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom P + ∑ i, D (x i) • (X i * P))
    fun P Q => by
      simp only [AddMonoidAlgebra.map_add, mul_add, smul_add, Finset.sum_add_distrib]
      exact add_add_add_comm _ _ _ _

theorem symbolStep_apply (P : MvPolynomial (Fin d) L) : symbolStep D x P =
    AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom P + ∑ i, D (x i) • (X i * P) := rfl

theorem coeff_symbolStep (P : MvPolynomial (Fin d) L) (α : Fin d →₀ ℕ) :
    (symbolStep D x P).coeff α = D (P.coeff α) + ∑ i, D (x i) * (X i * P).coeff α := by
  rw [symbolStep_apply, MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  rfl

theorem symbolStep_monomial (α : Fin d →₀ ℕ) (c : L) : symbolStep D x (monomial α c) =
    monomial α (D c) + ∑ i, D (x i) • (X i * monomial α c) := by
  rw [symbolStep_apply, add_left_inj]
  exact AddMonoidAlgebra.map_single _ c α

theorem symbolStep_smul (f : L) (P : MvPolynomial (Fin d) L) :
    symbolStep D x (f • P) = D f • P + f • symbolStep D x P := by
  refine MvPolynomial.ext _ _ fun α => ?_
  simp only [coeff_symbolStep, mul_smul_comm, MvPolynomial.coeff_add, MvPolynomial.coeff_smul,
    smul_eq_mul, Derivation.leibniz, mul_left_comm _ f, ← Finset.mul_sum]
  ring

theorem pderiv_symbolStep (i : Fin d) (P : MvPolynomial (Fin d) L) :
    pderiv i (symbolStep D x P) = symbolStep D x (pderiv i P) + D (x i) • P := by
  have hmap : pderiv i (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom P) =
      AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (pderiv i P) := by
    refine MvPolynomial.ext _ _ fun α => ?_
    simp [coeff_pderiv, mul_comm]
  rw [symbolStep_apply, symbolStep_apply, map_add, hmap, add_assoc, add_right_inj]
  simp [Finset.sum_add_distrib, Pi.single_apply]

def symbol (m : ℕ) : MvPolynomial (Fin d) L := (symbolStep D x)^[m] 1

theorem symbol_zero : symbol D x 0 = 1 := rfl

theorem symbol_succ (m : ℕ) : symbol D x (m + 1) = symbolStep D x (symbol D x m) :=
  Function.iterate_succ_apply' _ _ _

theorem pderiv_symbol (i : Fin d) (m : ℕ) : pderiv i (symbol D x m) =
    ∑ j ∈ Finset.range m, m.choose (j + 1) • (D^[j + 1] (x i) • symbol D x (m - (j + 1))) := by
  have h : (symbolStep D x)^[m] (x i • 1) = pderiv i (symbol D x m) + x i • symbol D x m := by
    induction m with
    | zero => simp [symbol_zero]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_add, symbolStep_smul, symbol_succ,
        pderiv_symbolStep, add_assoc]
  rw [iterate_smul (symbolStep_smul D x), Finset.sum_range_succ', Nat.choose_zero_right,
    one_smul] at h
  exact (add_right_cancel h).symm

theorem coeff_symbol_of_lt {m : ℕ} {α : Fin d →₀ ℕ} (h : m < α.degree) :
    (symbol D x m).coeff α = 0 := by
  induction m generalizing α with
  | zero =>
    have hα : 0 ≠ α := by rintro rfl; simp at h
    simp only [symbol_zero, MvPolynomial.coeff_one, hα, ↓reduceIte]
  | succ m ih =>
    rw [symbol_succ, coeff_symbolStep, ih (by omega), map_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    rw [coeff_X_mul', ite_eq_right_iff]
    refine fun hi => ih ?_
    rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hi), map_add,
      Finsupp.degree_single] at h
    omega

theorem coeff_zero_symbol {m : ℕ} (hm : 1 ≤ m) : (symbol D x m).coeff 0 = 0 := by
  have h (m : ℕ) : (symbol D x (m + 1)).coeff 0 = D ((symbol D x m).coeff 0) := by
    simp [symbol_succ, coeff_symbolStep, coeff_X_mul']
  induction m, hm using Nat.le_induction with
  | base => exact (h 0).trans (by simp [symbol_zero])
  | succ m _ ih => rw [h, ih, map_zero]

variable {D x} {B : Subring L} {p : ℕ}

theorem coeff_mem_multiples (hp : p.Prime) {P : MvPolynomial (Fin d) L} {α : Fin d →₀ ℕ} {i : Fin d}
    (hP : P.coeff α ∈ B) (h : ∀ β, (pderiv i P).coeff β ∈ multiples B p) (hi : ¬p ∣ α i) :
    P.coeff α ∈ multiples B p := by
  obtain ⟨β, rfl⟩ : ∃ β, β + Finsupp.single i 1 = α :=
    ⟨_, Finsupp.sub_add_single_one_cancel fun e => hi (e ▸ dvd_zero p)⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at hi
  obtain ⟨u, v, e⟩ := (hp.coprime_iff_not_dvd.2 hi).isCoprime
  have e' : (u : L) * p + v * (β i + 1) = 1 := by simpa using congrArg (Int.cast : ℤ → L) e
  obtain ⟨b, hb, eb⟩ := mem_multiples.1 (h β)
  rw [coeff_pderiv] at eb
  refine mem_multiples.2
    ⟨_, B.add_mem (B.mul_mem (intCast_mem B u) hP) (B.mul_mem (intCast_mem B v) hb), ?_⟩
  linear_combination v * eb + P.coeff (β + Finsupp.single i 1) * e'

variable (hD : Set.MapsTo D B B) (hx : ∀ i, D (x i) ∈ B)
include hD hx

theorem coeff_symbol_mem (m : ℕ) (α : Fin d →₀ ℕ) : (symbol D x m).coeff α ∈ B := by
  induction m generalizing α with
  | zero =>
    rw [symbol_zero, MvPolynomial.coeff_one]
    split_ifs
    exacts [B.one_mem, B.zero_mem]
  | succ m ih =>
    rw [symbol_succ, coeff_symbolStep]
    refine B.add_mem (hD (ih α)) (B.sum_mem fun i _ => B.mul_mem (hx i) ?_)
    rw [coeff_X_mul']
    split_ifs
    exacts [ih _, B.zero_mem]

theorem exists_symbol_prime_eq (hp : p.Prime) : ∃ P : MvPolynomial (Fin d) L,
    symbol D x p = ∑ i, D^[p] (x i) • X i + P ∧
      ∀ α, P.coeff α ∈ multiples B p ∨ P.coeff α ∈ B ∧ ∃ i, α = Finsupp.single i p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  obtain ⟨P, hP⟩ : ∃ P, P = symbol D x (r + 1) - ∑ i, D^[r + 1] (x i) • X i := ⟨_, rfl⟩
  have hiter (j : ℕ) (i : Fin d) : D^[j + 1] (x i) ∈ B := hD.iterate j (hx i)
  have hderiv (i : Fin d) (β : Fin d →₀ ℕ) : (pderiv i P).coeff β ∈ multiples B (r + 1) := by
    have hlinear : pderiv i (∑ j, D^[r + 1] (x j) • X j : MvPolynomial (Fin d) L) =
        D^[r + 1] (x i) • 1 := by simp [Pi.single_apply]
    rw [hP, map_sub, hlinear, pderiv_symbol, Finset.sum_range_succ, Nat.choose_self, one_smul,
      Nat.sub_self, symbol_zero, add_sub_cancel_right, MvPolynomial.coeff_sum]
    refine sum_mem fun j hj => ?_
    obtain ⟨m, hm⟩ := hp.dvd_choose_self j.add_one_ne_zero (by simpa using hj)
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, nsmul_eq_mul, hm, Nat.cast_mul]
    exact mul_mem_multiples (mem_multiples.2 ⟨m, natCast_mem B m, rfl⟩)
      (B.mul_mem (hiter j i) (coeff_symbol_mem hD hx _ β))
  refine ⟨P, by rw [hP, add_sub_cancel], fun α => ?_⟩
  have hcoeff : P.coeff α = (symbol D x (r + 1)).coeff α -
      ∑ i, D^[r + 1] (x i) * if Finsupp.single i 1 = α then 1 else 0 := by
    simp only [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_X, smul_eq_mul]
  have hmem : P.coeff α ∈ B := hcoeff ▸ B.sub_mem (coeff_symbol_mem hD hx _ α)
    (B.sum_mem fun i _ => B.mul_mem (hiter r i) (by split_ifs <;> simp))
  rcases eq_or_ne α 0 with rfl | hα
  · left
    rw [hcoeff, coeff_zero_symbol D x hp.one_le]
    simp
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hα
  by_cases hdvd : r + 1 ∣ α i
  swap
  · exact .inl (coeff_mem_multiples hp hmem (hderiv i) hdvd)
  obtain ⟨β, hβ⟩ : ∃ β, α = Finsupp.single i (r + 1) + β :=
    exists_add_of_le (Finsupp.single_le_iff.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd))
  rcases eq_or_ne β 0 with rfl | hβ₀
  · exact .inr ⟨hmem, i, hβ.trans (add_zero _)⟩
  have hdeg : r + 1 < α.degree := by
    have := mt (Finsupp.degree_eq_zero_iff β).1 hβ₀
    rw [hβ, map_add, Finsupp.degree_single]
    omega
  have hne (j : Fin d) : Finsupp.single j 1 ≠ α := fun e => by
    rw [← e, Finsupp.degree_single] at hdeg
    omega
  left
  rw [hcoeff, coeff_symbol_of_lt D x hdeg]
  simp [hne]

end Symbols

theorem exists_monomials {V : Type} (f : Fin d → Function.End V)
    (hf : ∀ i j, Commute (f i) (f j)) (w : V) :
    ∃ v : (Fin d →₀ ℕ) → V, v 0 = w ∧ ∀ i m α, v (Finsupp.single i m + α) = (f i)^[m] (v α) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → Multiplicative ℕ) →* Function.End V,
      ∀ i m, φ (Pi.mulSingle i (.ofAdd m)) = f i ^ m :=
    ⟨MonoidHom.noncommPiCoprod (fun i => powersHom _ (f i)) fun i j _ _ _ => (hf i j).pow_pow _ _,
      fun i m => MonoidHom.noncommPiCoprod_mulSingle _ i _⟩
  refine ⟨fun α => φ (fun i => .ofAdd (α i)) w, congrFun φ.map_one w, fun i m α => ?_⟩
  have e : (fun j => Multiplicative.ofAdd ((Finsupp.single i m + α : Fin d →₀ ℕ) j)) =
      Pi.mulSingle i (.ofAdd m) * fun j => Multiplicative.ofAdd (α j) := by
    funext j
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  beta_reduce
  rw [e, map_mul, hφ]
  rfl

variable [Fintype ι] {A : Derivation k L L → Matrix ι ι L}

def nablaMatrix (A : Derivation k L L → Matrix ι ι L) (D : Derivation k L L) (M : Matrix ι ι L) :
    Matrix ι ι L :=
  M.map D + A D * M

theorem nablaMatrix_comm (hA : IsConnection A) {D E : Derivation k L L} (h : ⁅D, E⁆ = 0)
    (M : Matrix ι ι L) :
    nablaMatrix A D (nablaMatrix A E M) = nablaMatrix A E (nablaMatrix A D M) := by
  have hA₀ : A 0 = 0 := by simpa using hA.smul 0 0
  have hflat := congrArg (· * M) (hA.lie D E)
  have hcomm : (M.map E).map D = (M.map D).map E :=
    Matrix.ext fun s t => sub_eq_zero.1 (Derivation.congr_fun h (M s t))
  simp only [h, hA₀, zero_mul, add_mul, sub_mul, mul_assoc] at hflat
  simp only [nablaMatrix, Matrix.map_add _ (map_add D), Matrix.map_add _ (map_add E),
    Frobenius.map_mul_derivation, hcomm, mul_add]
  linear_combination (norm := abel) -hflat

variable [CharZero k] [DecidableEq ι]

theorem iterMatrix_eq_apply_symbol (hA : IsConnection A) {x : Fin d → L}
    (hx : IsTranscendenceBasis k x) {δ : Fin d → Derivation k L L} (hδ : IsDual x δ)
    {v : (Fin d →₀ ℕ) → Matrix ι ι L} (hv₀ : v 0 = 1)
    (hv : ∀ i α, v (Finsupp.single i 1 + α) = nablaMatrix A (δ i) (v α))
    {φ : MvPolynomial (Fin d) L →ₗ[L] Matrix ι ι L} (hφ : ∀ α c, φ (monomial α c) = c • v α)
    (D : Derivation k L L) (m : ℕ) : iterMatrix D (A D) m = φ (symbol D x m) := by
  have hsum (M : Matrix ι ι L) : ∑ i, D (x i) • nablaMatrix A (δ i) M = M.map D + A D * M := by
    rw [connection_eq_sum hA hx hδ D]
    simp only [nablaMatrix, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul,
      add_left_inj]
    ext s t
    rw [Matrix.map_apply, chain_rule hx hδ D (M s t), Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hstep (P : MvPolynomial (Fin d) L) : φ (symbolStep D x P) = (φ P).map D + A D * φ P := by
    induction P using MvPolynomial.induction_on' with
    | monomial α c =>
      have hX (i : Fin d) : φ (D (x i) • (X i * monomial α c)) =
          c • D (x i) • nablaMatrix A (δ i) (v α) := by
        rw [map_smul, ← pow_one (X i), ← monomial_single_add, hφ, hv, smul_comm]
      rw [symbolStep_monomial, map_add, map_sum]
      simp only [hX, hφ]
      rw [← Finset.smul_sum, hsum, Matrix.mul_smul, smul_add, ← add_assoc, add_left_inj]
      exact Matrix.ext fun s t => (Coordinates.derivation_smul D c (v α s t)).symm
    | add P Q hP hQ =>
      simp only [map_add, hP, hQ, Matrix.map_add _ (map_add D), mul_add]
      exact add_add_add_comm _ _ _ _
  induction m with
  | zero => exact ((hφ 0 1).trans ((one_smul L _).trans hv₀)).symm
  | succ m ih => rw [symbol_succ, hstep, ← ih, iterMatrix]

theorem exists_iterMatrix_prime_eq {A : Derivation k L L → Matrix ι ι L} (hA : IsConnection A)
    {x : Fin d → L} (hx : IsTranscendenceBasis k x) {δ : Fin d → Derivation k L L} (hδ : IsDual x δ)
    {C : Subring L} (hδC : ∀ i, Set.MapsTo (δ i) C C) (hAC : ∀ i s t, A (δ i) s t ∈ C)
    {D : Derivation k L L} (hD : ∀ i, D (x i) ∈ C) {p : ℕ} (hp : p.Prime) :
    ∃ (c : Fin d → L) (W : Matrix ι ι L), (∀ i, c i ∈ C) ∧ (∀ s t, W s t ∈ C) ∧
      iterMatrix D (A D) p = ∑ i, D^[p] (x i) • A (δ i) +
        ∑ i, c i • iterMatrix (δ i) (A (δ i)) p + (p : L) • W := by
  obtain ⟨v, hv₀, hv⟩ := exists_monomials (fun i => nablaMatrix A (δ i))
    (fun i j => funext (nablaMatrix_comm hA (lie_dual hx hδ i j))) 1
  have hvC (α : Fin d →₀ ℕ) : ∀ s t, v α s t ∈ C := by
    induction α using Finsupp.induction with
    | zero => exact hv₀ ▸ Frobenius.one_apply_mem
    | single_add i m α _ _ ih =>
      rw [hv]
      exact iterate_of_stable (f := nablaMatrix A (δ i)) (fun M => ∀ s t, M s t ∈ C) (fun M hM s t =>
        C.add_mem (hδC i (hM s t)) (C.sum_mem fun l _ => C.mul_mem (hAC i s l) (hM l t))) ih m
  have hsingle (i : Fin d) (m : ℕ) : v (Finsupp.single i m) = iterMatrix (δ i) (A (δ i)) m := by
    rw [← add_zero (Finsupp.single i m), hv, hv₀, Coordinates.iterMatrix_eq_iterate]
    rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin d) L →ₗ[L] Matrix ι ι L,
      ∀ α c, φ (monomial α c) = c • v α :=
    ⟨Finsupp.linearCombination L v ∘ₗ (basisMonomials (Fin d) L).repr.toLinearMap,
      fun α c => Finsupp.linearCombination_single L c α⟩
  have hX (i : Fin d) : φ (X i) = A (δ i) := by
    refine (hφ _ 1).trans ?_
    rw [hsingle, one_smul, iterMatrix, iterMatrix, mul_one, add_eq_right]
    ext s t
    simp [Matrix.one_apply, apply_ite (δ i)]
  have hDC : Set.MapsTo D C C := fun z hz => by
    rw [chain_rule hx hδ D z]
    exact C.sum_mem fun i _ => C.mul_mem (hδC i hz) (hD i)
  obtain ⟨P, eP, hP⟩ := exists_symbol_prime_eq hDC hD hp
  have hterm (α : Fin d →₀ ℕ) : ∃ (c : Fin d → L) (b : L), (∀ i, c i ∈ C) ∧ b ∈ C ∧
      P.coeff α • v α = ∑ i, c i • iterMatrix (δ i) (A (δ i)) p + (p : L) • b • v α := by
    rcases hP α with h | ⟨h, i, hi⟩
    · obtain ⟨b, hb, e⟩ := mem_multiples.1 h
      exact ⟨0, b, fun _ => C.zero_mem, hb, by simp [← e, mul_smul]⟩
    · refine ⟨fun j => if j = i then P.coeff α else 0, 0, fun j => ?_, C.zero_mem, ?_⟩
      · exact ite_mem.2 ⟨fun _ => h, fun _ => C.zero_mem⟩
      · simp [hi, hsingle]
  choose c b hc hb e using hterm
  refine ⟨fun i => ∑ α ∈ P.support, c α i, ∑ α ∈ P.support, b α • v α,
    fun i => C.sum_mem fun α _ => hc α i, fun s t => ?_, ?_⟩
  · rw [Matrix.sum_apply]
    exact C.sum_mem fun α _ => C.mul_mem (hb α) (hvC α s t)
  rw [iterMatrix_eq_apply_symbol hA hx hδ hv₀ (fun i => hv i 1) hφ D, eP]
  conv_lhs => rw [P.as_sum]
  simp only [map_add, map_sum, map_smul, hX, hφ, e, Finset.sum_add_distrib, Finset.sum_smul,
    Finset.smul_sum]
  rw [add_assoc, Finset.sum_comm]

end GrothendieckKatz.Independence
