import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

namespace GrothendieckKatz.Induction

variable {k K Ω ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Fintype ι]

section Leibniz

variable (D : Derivation k Ω Ω) (A M N : Matrix ι ι Ω)

theorem map_derivation_mul : (M * N).map D = M.map D * N + M * N.map D := by
  ext a b
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

def covariant : Matrix ι ι Ω →+ Matrix ι ι Ω :=
  AddMonoidHom.mk' (fun M => M.map D + A * M) fun M N => by
    rw [Matrix.map_add _ (map_add D), mul_add, add_add_add_comm]

theorem covariant_apply : covariant D A M = M.map D + A * M := rfl

theorem covariant_mul : covariant D A (M * N) = covariant D A M * N + M * N.map D := by
  rw [covariant_apply, covariant_apply, map_derivation_mul, add_mul, mul_assoc, add_right_comm]

theorem covariant_smul (f : Ω) (M : Matrix ι ι Ω) :
    covariant D A (f • M) = D f • M + f • covariant D A M := by
  ext a b
  simp only [covariant_apply, Matrix.mul_smul, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

end Leibniz

theorem commute_covariant {D E : Derivation k Ω Ω} {A B : Matrix ι ι Ω}
    (hDE : Function.Commute D E) (h : covariant D A B = covariant E B A) :
    Function.Commute (covariant D A) (covariant E B) := by
  intro M
  have hM : (M.map E).map D = (M.map D).map E := Matrix.ext fun a b => hDE (M a b)
  rw [covariant_apply E B M, covariant_apply D A M, map_add, map_add, covariant_mul, covariant_mul,
    h, covariant_apply D A (M.map E), covariant_apply E B (M.map D), hM]
  abel

theorem semiconj_covariant_map (σ : K →+* Ω) {D : Derivation k K K} {D' : Derivation k Ω Ω}
    (h : ∀ z, D' (σ z) = σ (D z)) (A : Matrix ι ι K) :
    Function.Semiconj (fun M : Matrix ι ι K => M.map σ) (covariant D A)
      (covariant D' (A.map σ)) := by
  intro M
  ext a b
  simp [covariant_apply, Matrix.mul_apply, h]

theorem semiconj_covariant_mul {D : Derivation k Ω Ω} {A B Y : Matrix ι ι Ω}
    (h : covariant D A Y = Y * B) :
    Function.Semiconj (fun M : Matrix ι ι Ω => Y * M) (covariant D B) (covariant D A) := by
  intro M
  change Y * covariant D B M = covariant D A (Y * M)
  rw [covariant_mul, h, covariant_apply, mul_add, mul_assoc, add_comm]

def PowersVanish (D : Derivation k Ω Ω) (A : Matrix ι ι Ω) : Prop :=
  ∀ (M : Matrix ι ι Ω) (a b : ι), ZeroModP fun p => (⇑(covariant D A))^[p] M a b

variable [DecidableEq ι]

theorem iterMatrix_eq_iterate_covariant (D : Derivation k Ω Ω) (A : Matrix ι ι Ω) (m : ℕ) :
    iterMatrix D A m = (⇑(covariant D A))^[m] 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, covariant_apply, iterMatrix]

theorem map_iterMatrix_ringHom (σ : K →+* Ω) {D : Derivation k K K} {D' : Derivation k Ω Ω}
    (h : ∀ z, D' (σ z) = σ (D z)) (A : Matrix ι ι K) (m : ℕ) :
    (iterMatrix D A m).map σ = iterMatrix D' (A.map σ) m := by
  simpa [iterMatrix_eq_iterate_covariant] using (semiconj_covariant_map σ h A).iterate_right m 1

theorem covariant_eq_zero_iff {D : Derivation k Ω Ω} {A Y Z : Matrix ι ι Ω} (h : Y * Z = 1) :
    covariant D A Y = 0 ↔ Z.map D = Z * A := by
  have h' : Z * Y = 1 := mul_eq_one_comm.1 h
  have h1 : (1 : Matrix ι ι Ω).map D = 0 := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have e := covariant_mul D A Y Z
  rw [h, covariant_apply D A 1, h1, zero_add, mul_one] at e
  refine ⟨fun hY => ?_, fun hZ => ?_⟩
  · rw [hY, zero_mul, zero_add] at e
    rw [e, ← mul_assoc, h', one_mul]
  · rw [hZ, ← mul_assoc, h, one_mul, right_eq_add] at e
    rw [← mul_one (covariant D A Y), ← h', ← mul_assoc, e, zero_mul]

variable [CharZero k] {d : ℕ} {x : Fin d → Ω} {D : Fin d → Derivation k Ω Ω} {i : Fin d}
  {A : Matrix ι ι Ω}

theorem zeroModP_iterate_covariant_smul_one (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    (h : ∀ a b, ZeroModP fun p => iterMatrix (D i) A p a b) (f : Ω) (a b : ι) :
    ZeroModP fun p => (⇑(covariant (D i) A))^[p] (f • (1 : Matrix ι ι Ω)) a b := by
  obtain ⟨R, hR, hsub, hs⟩ :=
    exists_stable hx (D i) ((Set.finite_range fun t : ι × ι => A t.1 t.2).insert f)
  have hA : ∀ a b, A a b ∈ R := fun a b => hsub (Or.inr ⟨(a, b), rfl⟩)
  have hmem : ∀ m a b, (⇑(covariant (D i) A))^[m] (1 : Matrix ι ι Ω) a b ∈ R := by
    refine iterate_of_stable (fun M : Matrix ι ι Ω => ∀ a b, M a b ∈ R) (z := 1)
      (fun M hM a b => ?_) fun a b => ?_
    · rw [covariant_apply, Matrix.add_apply, Matrix.mul_apply]
      exact add_mem (hs _ (hM a b)) (sum_mem fun c _ => mul_mem (hA a c) (hM c b))
    · rw [Matrix.one_apply]
      split_ifs
      exacts [one_mem R, zero_mem R]
  have hleibniz := zeroModP_leibniz (covariant_smul (D i) A) (Matrix.entryLinearMap Ω Ω a b) hR
    (f := f) (v := 1) (iterate_of_stable (· ∈ R) hs (hsub (Set.mem_insert f _)))
    fun m => hmem m a b
  refine zeroModP_congr (zeroModP_add hleibniz (zeroModP_add (zeroModP_mul (h a b) f)
    (zeroModP_mul (zeroModP_dual hx hD i f) ((1 : Matrix ι ι Ω) a b)))) fun p => ?_
  simp [iterMatrix_eq_iterate_covariant]

theorem powersVanish_of_iterMatrix (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    (h : ∀ a b, ZeroModP fun p => iterMatrix (D i) A p a b) : PowersVanish (D i) A := by
  intro M a b
  induction M using Matrix.induction_on' with
  | h_zero => exact zeroModP_of_eq_zero fun p _ => by simp
  | h_add M N hM hN => exact zeroModP_congr (zeroModP_add hM hN) fun p => by simp
  | h_std_basis s t f =>
    obtain ⟨E, hE, e⟩ : ∃ E : Matrix ι ι Ω,
        E.map (D i) = 0 ∧ Matrix.single s t f = (f • (1 : Matrix ι ι Ω)) * E :=
      ⟨Matrix.single s t 1, by simp, by simp⟩
    have hc : Function.Commute (covariant (D i) A) fun M : Matrix ι ι Ω => M * E :=
      fun M => by simp [covariant_mul, hE]
    refine zeroModP_congr (zeroModP_sum fun c =>
      zeroModP_mul (zeroModP_iterate_covariant_smul_one hx hD h f a c) (E c b)) fun p => ?_
    rw [e, hc.iterate_left p]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end GrothendieckKatz.Induction
