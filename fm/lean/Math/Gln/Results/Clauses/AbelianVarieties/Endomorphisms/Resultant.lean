import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Polynomial

namespace ResultantDeterminant

theorem eq_prod_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Q : Polynomial Ω) (hQ : Q.Monic) (D : Polynomial Ω → Ω) (hmul : ∀ F G, D (F * G) = D F * D G)
    (hC : ∀ a, D (C a) = a ^ Q.natDegree) (hX : ∀ t, D (C t - X) = Q.eval t) (G : Polynomial Ω) : D G = (Q.roots.map fun z => G.eval z).prod := by
  have hcard := (IsAlgClosed.splits Q).natDegree_eq_card_roots
  have hC' : ∀ a, D (C a) = (Q.roots.map fun z => (C a).eval z).prod := fun a => by
    simp [hC, hcard]
  have hmul' : ∀ F G : Polynomial Ω, D F = (Q.roots.map fun z => F.eval z).prod → D G = (Q.roots.map fun z => G.eval z).prod →
      D (F * G) = (Q.roots.map fun z => (F * G).eval z).prod := fun F G hF hG => by
    rw [hmul, hF, hG, ← Multiset.prod_map_mul]; simp only [eval_mul]
  have hG : G ∈ Submonoid.closure ({C a | a : Ω} ∪ {X + C a | a : Ω}) := IsAlgClosed.splits G
  induction hG using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hC' a
    · have e : (X + C a : Polynomial Ω) = C (-1) * (C (-a) - X) := by simp only [map_neg, map_one]; ring
      rw [e]
      refine hmul' _ _ (hC' _) ?_
      rw [hX, (IsAlgClosed.splits Q).eval_eq_prod_roots_of_monic hQ]
      simp only [eval_sub, eval_C, eval_X]
  | one => simpa only [map_one] using hC' 1
  | mul x y _ _ hx hy => exact hmul' x y hx hy

def form {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (Φ : MvPolynomial (Fin d) ℚ) (G : A[X]) : A :=
  MvPolynomial.aeval (fun i : Fin d => G.coeff i) Φ

theorem map_form {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) {d : ℕ} (Φ : MvPolynomial (Fin d) ℚ) (G : A[X]) :
    f (form Φ G) = form Φ (G.map (f : A →+* B)) := by
  unfold form
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [coeff_map, RingHom.coe_coe]

def pol {A : Type} [CommRing A] {d : ℕ} (c : Fin (d + 1) → A) : A[X] := ∑ i, C (c i) * X ^ (i : ℕ)

theorem map_pol {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {d : ℕ} (c : Fin (d + 1) → A) : (pol c).map f = pol fun i => f (c i) := by
  simp [pol, Polynomial.map_sum]

theorem natDegree_pol {A : Type} [CommRing A] {d : ℕ} (c : Fin (d + 1) → A) : (pol c).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)

theorem pol_coeff {A : Type} [CommRing A] {d : ℕ} (G : A[X]) (hG : G.natDegree ≤ d) : (pol fun i : Fin (d + 1) => G.coeff i) = G := by
  rw [pol, Fin.sum_univ_eq_sum_range (fun i => C (G.coeff i) * X ^ i)]
  exact (G.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hG)).symm

theorem eq_of_int {σ : Type} (a b : MvPolynomial σ ℚ)
    (h : ∀ c : σ → ℤ, MvPolynomial.aeval (fun i => (c i : ℚ)) a = MvPolynomial.aeval (fun i => (c i : ℚ)) b) : a = b := by
  refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ)) (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  choose c hc using fun i => hx i (Set.mem_univ i)
  obtain rfl : x = fun i => (c i : ℚ) := funext fun i => (hc i).symm
  exact h c

theorem sum_eq {d N : ℕ} {Φ : MvPolynomial (Fin d) ℚ} (hΦ : Φ.IsHomogeneous N) {m : Fin d →₀ ℕ} (hm : m ∈ Φ.support) : ∑ i, m i = N := by
  rw [← Finsupp.degree_eq_sum, hΦ.degree_eq_sum_deg_support hm]; rfl

section
variable (H : ℤ[X] → ℚ) (Φ : ∀ d : ℕ, MvPolynomial (Fin (d + 1)) ℚ)
  (hΦ : ∀ (d : ℕ) (F : ℤ[X]), F.natDegree ≤ d → H F = form (Φ d) (F.map (Int.castRingHom ℚ)))
  (hmul : ∀ F G, H F ≠ 0 → H G ≠ 0 → H (F * G) = H F * H G) (hone : H 1 = 1)
include hΦ

theorem form_int {A : Type} [CommRing A] [Algebra ℚ A] (d : ℕ) (F : ℤ[X]) (hF : F.natDegree ≤ d) :
    form (Φ d) (F.map (Int.castRingHom A)) = algebraMap ℚ A (H F) := by
  have := map_form (Algebra.ofId ℚ A) (Φ d) (F.map (Int.castRingHom ℚ))
  rw [← hΦ d F hF, Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom A)] at this
  exact this.symm

include hone in
theorem form_one {A : Type} [CommRing A] [Algebra ℚ A] (d : ℕ) : form (Φ d) (1 : A[X]) = 1 := by
  have := form_int H Φ hΦ (A := A) d 1 (by simp)
  rwa [Polynomial.map_one, hone, map_one] at this

include hmul hone in
theorem form_mul {A : Type} [CommRing A] [Algebra ℚ A] (d e f : ℕ) (hf : d + e ≤ f) (F G : A[X]) (hF : F.natDegree ≤ d) (hG : G.natDegree ≤ e) :
    form (Φ f) (F * G) = form (Φ d) F * form (Φ e) G := by
  let R := MvPolynomial (Fin (d + 1) ⊕ Fin (e + 1)) ℚ
  let F₀ : R[X] := pol fun i => MvPolynomial.X (Sum.inl i)
  let G₀ : R[X] := pol fun i => MvPolynomial.X (Sum.inr i)
  have spec : ∀ {B : Type} [CommRing B] [Algebra ℚ B] (x : Fin (d + 1) ⊕ Fin (e + 1) → B),
      MvPolynomial.aeval x (form (Φ d) F₀) = form (Φ d) (pol fun i => x (.inl i)) ∧
      MvPolynomial.aeval x (form (Φ e) G₀) = form (Φ e) (pol fun i => x (.inr i)) ∧
      MvPolynomial.aeval x (form (Φ f) (F₀ * G₀)) = form (Φ f) ((pol fun i => x (.inl i)) * pol fun i => x (.inr i)) := by
    intro B _ _ x
    simp only [map_form, Polynomial.map_mul, F₀, G₀, map_pol, RingHom.coe_coe, MvPolynomial.aeval_X, and_self]
  have one := spec (B := ℚ) (Sum.elim (fun i => (1 : ℚ[X]).coeff i) fun i => (1 : ℚ[X]).coeff i)
  simp only [Sum.elim_inl, Sum.elim_inr] at one
  rw [pol_coeff 1 (by simp), pol_coeff 1 (by simp), form_one H Φ hΦ hone, form_one H Φ hΦ hone] at one
  have h₁ : form (Φ d) F₀ ≠ 0 := fun h => by simpa [h] using one.1
  have h₂ : form (Φ e) G₀ ≠ 0 := fun h => by simpa [h] using one.2.1
  have key : form (Φ d) F₀ * form (Φ e) G₀ * form (Φ f) (F₀ * G₀) = form (Φ d) F₀ * form (Φ e) G₀ * (form (Φ d) F₀ * form (Φ e) G₀) := by
    refine eq_of_int _ _ fun c => ?_
    obtain ⟨s₁, s₂, s₃⟩ := spec (B := ℚ) fun i => (c i : ℚ)
    have e₁ : (pol fun i => (c (.inl i) : ℚ)) = (pol fun i => c (.inl i)).map (Int.castRingHom ℚ) := by
      rw [map_pol]; simp only [eq_intCast]
    have e₂ : (pol fun i => (c (.inr i) : ℚ)) = (pol fun i => c (.inr i)).map (Int.castRingHom ℚ) := by
      rw [map_pol]; simp only [eq_intCast]
    rw [e₁, ← hΦ d _ (natDegree_pol _)] at s₁
    rw [e₂, ← hΦ e _ (natDegree_pol _)] at s₂
    rw [e₁, e₂, ← Polynomial.map_mul,
      ← hΦ f _ (natDegree_mul_le.trans ((add_le_add (natDegree_pol _) (natDegree_pol _)).trans hf))] at s₃
    simp only [map_mul, s₁, s₂, s₃]
    by_cases z₁ : H (pol fun i => c (.inl i)) = 0
    · simp [z₁]
    by_cases z₂ : H (pol fun i => c (.inr i)) = 0
    · simp [z₂]
    rw [hmul _ _ z₁ z₂]
  have key' := mul_left_cancel₀ (mul_ne_zero h₁ h₂) key
  obtain ⟨s₁, s₂, s₃⟩ := spec (B := A) (Sum.elim (fun i => F.coeff i) fun i => G.coeff i)
  simp only [Sum.elim_inl, Sum.elim_inr] at s₁ s₂ s₃
  rw [pol_coeff F hF] at s₁ s₃
  rw [pol_coeff G hG] at s₂ s₃
  rw [← s₃, key', map_mul, s₁, s₂]

include hmul hone in
theorem form_indep {A : Type} [CommRing A] [Algebra ℚ A] (f : ℕ) (F : A[X]) (hF : F.natDegree ≤ f) : form (Φ F.natDegree) F = form (Φ f) F := by
  have := form_mul H Φ hΦ hmul hone F.natDegree 0 f (by simpa using hF) F 1 le_rfl (by simp)
  rw [mul_one, form_one H Φ hΦ hone, mul_one] at this
  exact this.symm

end

theorem form_C {A : Type} [CommRing A] [Algebra ℚ A] {N : ℕ} {Φ : MvPolynomial (Fin 1) ℚ} (hΦ : Φ.IsHomogeneous N) (a : A) :
    form Φ (C a) = a ^ N * form Φ (1 : A[X]) := by
  simp only [form, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := sum_eq hΦ hm
  simp only [Fin.sum_univ_one] at this
  simp [this, mul_comm]

theorem form_linear {N : ℕ} {Φ : MvPolynomial (Fin 2) ℚ} (hΦ : Φ.IsHomogeneous N) :
    (form Φ (C X - X : ℚ[X][X])).natDegree ≤ N ∧ (form Φ (C X - X : ℚ[X][X])).coeff N = form Φ (1 : ℚ[X]) := by
  have e : form Φ (C X - X : ℚ[X][X]) = ∑ m ∈ Φ.support, C (Φ.coeff m * (-1) ^ m 1) * X ^ m 0 := by
    simp only [form, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two, coeff_X, coeff_C]
    ring
  rw [e]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := sum_eq hΦ hm
    rw [Fin.sum_univ_two] at this
    omega
  · simp only [form, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff, coeff_C_mul_X_pow]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := sum_eq hΦ hm
    rw [Fin.sum_univ_two] at this
    by_cases h : m 1 = 0
    · have h' : N = m 0 := by omega
      simp [Fin.prod_univ_two, h, h', coeff_one]
    · have h' : N ≠ m 0 := by omega
      simp [Fin.prod_univ_two, h, h', coeff_one]

end ResultantDeterminant
open ResultantDeterminant

theorem resultant : St_resultant := by
  intro N H hform hmul hone
  choose Φ₀ hhom hval using hform
  let Φ : ∀ d : ℕ, MvPolynomial (Fin (d + 1)) ℚ := fun d => Φ₀ (d + 1)
  have hΦ : ∀ (d : ℕ) (F : ℤ[X]), F.natDegree ≤ d → H F = form (Φ d) (F.map (Int.castRingHom ℚ)) := fun d F hF => by
    have := hval (d + 1) fun i => F.coeff i
    rw [← pol, pol_coeff F hF] at this
    rw [this]
    simp [form, Φ, MvPolynomial.aeval_eq_eval]
  obtain ⟨hdeg, hlead⟩ := form_linear (hhom 2)
  rw [form_one H Φ hΦ hone 1] at hlead
  set P : ℚ[X] := form (Φ₀ 2) (C X - X : ℚ[X][X]) with hP
  have hmonic : P.Monic := monic_of_natDegree_le_of_coeff_eq_one N hdeg hlead
  have hN : P.natDegree = N := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hlead]; exact one_ne_zero)
  refine ⟨P, hmonic, hN, fun Ω _ _ _ F => ?_⟩
  have main := eq_prod_roots (P.map (algebraMap ℚ Ω)) (hmonic.map _) (fun G => form (Φ G.natDegree) G)
    (fun G G' => by
      rw [form_indep H Φ hΦ hmul hone _ _ natDegree_mul_le]
      exact form_mul H Φ hΦ hmul hone _ _ _ le_rfl G G' le_rfl le_rfl)
    (fun a => by
      rw [form_indep H Φ hΦ hmul hone 0 _ (by simp), hmonic.natDegree_map, hN]
      rw [show form (Φ 0) (C a) = _ from form_C (hhom 1) a, show form (Φ₀ 1) (1 : Polynomial Ω) = 1 from form_one H Φ hΦ hone 0, mul_one])
    (fun t => by
      rw [form_indep H Φ hΦ hmul hone 1 _ ((natDegree_sub_le _ _).trans (by simp)), eval_map_algebraMap, hP, map_form]
      simp [Φ])
    (F.map (Int.castRingHom Ω))
  rw [form_indep H Φ hΦ hmul hone F.natDegree _ natDegree_map_le, form_int H Φ hΦ _ F le_rfl] at main
  rw [← eq_ratCast (algebraMap ℚ Ω), main, aroots_def]
  simp only [eval_map, aeval_def, algebraMap_int_eq]

theorem det_aeval : St_det_aeval := by
  intro k Ω _ _ _ _ n M F
  have main := eq_prod_roots (M.map (algebraMap k Ω)).charpoly (Matrix.charpoly_monic _) (fun G => (aeval (M.map (algebraMap k Ω)) G).det)
    (fun G G' => by rw [map_mul, Matrix.det_mul])
    (fun a => by
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.charpoly_natDegree_eq_dim])
    (fun t => by rw [Matrix.eval_charpoly, map_sub, aeval_C, aeval_X]; rfl)
    (F.map (algebraMap ℤ Ω))
  rw [aeval_map_algebraMap, Matrix.charpoly_map] at main
  rw [RingHom.map_det, aroots_def]
  have e : (algebraMap k Ω).mapMatrix (aeval M F) = aeval (M.map (algebraMap k Ω)) F :=
    (aeval_algHom_apply ((algebraMap k Ω).mapMatrix (m := Fin n)).toIntAlgHom M F).symm
  rw [e, main]
  simp only [eval_map_algebraMap]

end MainClauses.AbelianCuspForms
