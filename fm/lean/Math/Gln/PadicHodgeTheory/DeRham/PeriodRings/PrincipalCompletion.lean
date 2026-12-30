import Mathlib

noncomputable section

namespace DeRhamLocal.BdRAux

open AdicCompletion hiding map_zero

variable {R : Type} [CommRing R] {I : Ideal R} {ω : R}

theorem fg_of_eq (hI : I = Ideal.span {ω}) : I.FG := ⟨{ω}, by simp [hI]⟩

theorem mem_pow_iff (hI : I = Ideal.span {ω}) (k : ℕ) (a : R) : a ∈ I ^ k ↔ ω ^ k ∣ a := by
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem evalₐ_algebraMap (k : ℕ) (a : R) :
    evalₐ I k (algebraMap R (AdicCompletion I R) a) = Ideal.Quotient.mk _ a :=
  (evalₐ I k).commutes a

theorem evalₐ_eq_zero_iff (hI : I = Ideal.span {ω}) (k : ℕ) (x : AdicCompletion I R) :
    evalₐ I k x = 0 ↔ algebraMap R (AdicCompletion I R) ω ^ k ∣ x := by
  constructor
  · intro h
    have e : (I ^ k • ⊤ : Ideal R) = I ^ k := by ext x; simp
    have h1 : x ∈ (eval I R k).ker := by
      rw [LinearMap.mem_ker]
      exact (Ideal.quotientEquivAlgOfEq R e).injective (h.trans (map_zero _).symm)
    rw [← pow_smul_top_eq_ker_eval (fg_of_eq hI)] at h1
    refine Submodule.smul_induction_on (p := fun x => algebraMap R (AdicCompletion I R) ω ^ k ∣ x) h1 ?_ ?_
    · intro r hr y _
      obtain ⟨c, rfl⟩ := (mem_pow_iff hI k r).1 hr
      rw [Algebra.smul_def, map_mul, map_pow, mul_assoc]
      exact dvd_mul_right _ _
    · intro a b ha hb
      exact dvd_add ha hb
  · rintro ⟨y, rfl⟩
    rw [map_mul, ← map_pow, evalₐ_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.2 ((mem_pow_iff hI k _).2 dvd_rfl), zero_mul]

theorem eq_zero_of_dvd (hI : I = Ideal.span {ω}) {x : AdicCompletion I R}
    (h : ∀ k, algebraMap R (AdicCompletion I R) ω ^ k ∣ x) : x = 0 :=
  ext_evalₐ fun k => by rw [map_zero]; exact (evalₐ_eq_zero_iff hI k x).2 (h k)

theorem exists_near (hI : I = Ideal.span {ω}) (x : AdicCompletion I R) (k : ℕ) :
    ∃ a, algebraMap R (AdicCompletion I R) ω ^ k ∣ x - algebraMap R (AdicCompletion I R) a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I k x)
  exact ⟨a, (evalₐ_eq_zero_iff hI k _).1 (by rw [map_sub, evalₐ_algebraMap, ha, sub_self])⟩

theorem dvd_of_dvd (hI : I = Ideal.span {ω}) {k : ℕ} {a : R}
    (h : algebraMap R (AdicCompletion I R) ω ^ k ∣ algebraMap R (AdicCompletion I R) a) : ω ^ k ∣ a := by
  rw [← evalₐ_eq_zero_iff hI, evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at h
  exact (mem_pow_iff hI k a).1 h

theorem mem_nonZeroDivisors (hI : I = Ideal.span {ω}) (reg : ω ∈ nonZeroDivisors R) :
    algebraMap R (AdicCompletion I R) ω ∈ nonZeroDivisors (AdicCompletion I R) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  refine eq_zero_of_dvd hI fun k => ?_
  obtain ⟨a, y, ha⟩ := exists_near hI x k
  have h1 : algebraMap R (AdicCompletion I R) ω ^ (k + 1) ∣ algebraMap R (AdicCompletion I R) (ω * a) :=
    ⟨-y, by rw [map_mul]; linear_combination hx - algebraMap R (AdicCompletion I R) ω * ha⟩
  obtain ⟨c, hc⟩ := dvd_of_dvd hI h1
  have h2 : a = ω ^ k * c := by
    have := (mem_nonZeroDivisors_iff_left.1 reg) (a - ω ^ k * c) (by linear_combination hc)
    exact sub_eq_zero.1 this
  refine ⟨y + algebraMap R _ c, ?_⟩
  rw [h2, map_mul, map_pow] at ha
  linear_combination ha

theorem ker_eq (hI : I = Ideal.span {ω}) :
    RingHom.ker (evalₐ I 1) = Ideal.span {algebraMap R (AdicCompletion I R) ω} := by
  ext x
  rw [RingHom.mem_ker, evalₐ_eq_zero_iff hI, pow_one, Ideal.mem_span_singleton]

theorem isAdicComplete_ker (hI : I = Ideal.span {ω}) :
    IsAdicComplete (RingHom.ker (evalₐ I 1)) (AdicCompletion I R) := by
  have e : RingHom.ker (evalₐ I 1) = I.map (algebraMap R (AdicCompletion I R)) := by
    rw [ker_eq hI]
    exact ((congrArg (Ideal.map (algebraMap R (AdicCompletion I R))) hI).trans (by simp [Ideal.map_span])).symm
  rw [e]
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete (fg_of_eq hI))

variable {B : Type} [CommRing B]

theorem exists_hom (hI : I = Ideal.span {ω}) (f : R →+* B) (g : R →+* R)
    (dense : ∀ b k, ∃ a, f ω ^ k ∣ b - f a) (cont : ∀ k a, f ω ^ k ∣ f a → ω ^ k ∣ g a) :
    ∃ j : B →+* AdicCompletion I R, ∀ a, j (f a) = algebraMap R _ (g a) := by
  have key : ∀ k, ∃ F : B →+* R ⧸ I ^ k, ∀ b a, f ω ^ k ∣ b - f a → F b = Ideal.Quotient.mk _ (g a) := by
    intro k
    have surj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {f ω ^ k})).comp f) := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := dense b k
      exact ⟨a, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ha)).symm⟩
    have le : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {f ω ^ k})).comp f) ≤
        RingHom.ker ((Ideal.Quotient.mk (I ^ k)).comp g) := by
      intro a ha
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
      exact (mem_pow_iff hI k _).2 (cont k a (Ideal.mem_span_singleton.1 ha))
    refine ⟨(RingHom.liftOfSurjective _ surj ⟨_, le⟩).comp (Ideal.Quotient.mk _), fun b a h => ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)]
    exact RingHom.liftOfSurjective_comp_apply _ surj ⟨_, le⟩ a
  choose F hF using key
  refine ⟨liftRingHom I F fun {m n} hle => ?_, fun a => ext_evalₐ fun k => ?_⟩
  · ext b
    obtain ⟨a, ha⟩ := dense b n
    rw [RingHom.comp_apply, hF n b a ha, hF m b a ((pow_dvd_pow _ hle).trans ha)]
    rfl
  · rw [evalₐ_liftRingHom, evalₐ_algebraMap, hF k _ a (by simp)]

theorem hom_ext (hI : I = Ideal.span {ω}) (f : R →+* B) (dense : ∀ b k, ∃ a, f ω ^ k ∣ b - f a)
    {j j' : B →+* AdicCompletion I R} (h : ∀ a, j (f a) = j' (f a))
    (dvd : algebraMap R (AdicCompletion I R) ω ∣ j (f ω)) : j = j' := by
  refine RingHom.ext fun b => sub_eq_zero.1 (eq_zero_of_dvd hI fun k => ?_)
  obtain ⟨a, c, hc⟩ := dense b k
  have e : b = f a + f ω ^ k * c := by linear_combination hc
  refine (pow_dvd_pow_of_dvd dvd k).trans ⟨j c - j' c, ?_⟩
  rw [e]
  simp only [map_add, map_mul, map_pow, ← h]
  ring

theorem dense_of_one (f : R →+* B) (h : ∀ b, ∃ a, f ω ∣ b - f a) (b : B) (k : ℕ) : ∃ a, f ω ^ k ∣ b - f a := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a, c, hc⟩ := ih
    obtain ⟨a', c', hc'⟩ := h c
    refine ⟨a + ω ^ k * a', c', ?_⟩
    rw [map_add, map_mul, map_pow]
    linear_combination hc + f ω ^ k * hc'

theorem cont_of_one (f : R →+* B) (reg : f ω ∈ nonZeroDivisors B) (h : ∀ a, f ω ∣ f a → ω ∣ a) (k : ℕ) (a : R)
    (dvd : f ω ^ k ∣ f a) : ω ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a', rfl⟩ := h a ((dvd_pow_self _ k.succ_ne_zero).trans dvd)
    obtain ⟨c, hc⟩ := dvd
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih a' ⟨c, sub_eq_zero.1 (mem_nonZeroDivisors_iff_left.1 reg _ ?_)⟩)
    rw [map_mul] at hc
    linear_combination hc

end DeRhamLocal.BdRAux
