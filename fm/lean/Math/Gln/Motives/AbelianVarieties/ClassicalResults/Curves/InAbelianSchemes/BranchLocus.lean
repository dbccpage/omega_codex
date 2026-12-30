import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Matrix Pre
open scoped Polynomial

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K] {g n : ℕ} {M : Pre R n}

theorem exists_det_submatrix_ne_zero {ρ ι : Type} [Fintype ρ] [Fintype ι] [DecidableEq ι] (W : Matrix ρ ι K)
    (h : ∀ v, W *ᵥ v = 0 → v = 0) : ∃ j : ι → ρ, (W.submatrix j id).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := (Matrix.toLin' W).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have h1 : LinearMap.toMatrix' f * W = 1 := by
    rw [← LinearMap.toMatrix'_toLin' W, ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]
  generalize LinearMap.toMatrix' f = c at h1
  by_contra! h0
  have h2 : (c * W).det = Matrix.detRowAlternating.toMultilinearMap fun i => ∑ r, c i r • W r := by
    change Matrix.detRowAlternating.toMultilinearMap (c * W) = _
    congr 1
    funext i k
    simp [Matrix.mul_apply]
  rw [h1, det_one, MultilinearMap.map_sum, Finset.sum_eq_zero] at h2
  · exact one_ne_zero h2
  · intro j _
    rw [MultilinearMap.map_smul_univ]
    exact smul_eq_zero_of_right _ (h0 j)

theorem eval₂_smul_of_isHomogeneous {ι : Type} [Fintype ι] {F : MvPolynomial ι R} {e : ℕ} (he : F.IsHomogeneous e) (φ : R →+* S)
    (c : S) (p : ι → S) : eval₂ φ (c • p) F = c ^ e * eval₂ φ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem exists_primitive {ι : Type} [Fintype ι] (O : ValuationSubring K) {p : ι → K} (hp : p ≠ 0) :
    ∃ (c : K) (q : ι → O), O.subtype ∘ q = c • p ∧ IsLocalRing.residue O ∘ q ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (p i)
  have h0 : 0 < O.valuation (p i) := ((Valuation.pos_iff _).2 hk).trans_le (hi k)
  have h1 : p i ≠ 0 := (Valuation.pos_iff _).1 h0
  refine ⟨(p i)⁻¹, fun j => ⟨(p i)⁻¹ * p j, ?_⟩, rfl, Function.ne_iff.2 ⟨i, ?_⟩⟩
  · rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ h0]
    exact hi j
  · have : ∀ h, (⟨(p i)⁻¹ * p i, h⟩ : O) = 1 := fun _ => Subtype.ext (inv_mul_cancel₀ h1)
    simp [this]

theorem isIntegralElem_of_valuationSubring (φ : R →+* K) {t : K} (h : ∀ O : ValuationSubring K, (∀ r, φ r ∈ O) → t ∈ O) :
    φ.IsIntegralElem t := by
  let := φ.toAlgebra
  by_contra ht
  obtain ⟨O, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R K).toSubring) (x := t) ht
  exact h2 (h O fun r => h1 ((integralClosure R K).algebraMap_mem r))

theorem exists_monic_coeff_zero (φ : R →+* K) {t : K} (ht : t ≠ 0) (h : φ.IsIntegralElem t) (h' : φ.IsIntegralElem t⁻¹) :
    ∃ δ : R[X], δ.Monic ∧ δ.coeff 0 = 1 ∧ δ.eval₂ φ t = 0 := by
  obtain ⟨P, hP, hP0⟩ := h
  obtain ⟨Q, hQ, hQ0⟩ := h'
  have := φ.domain_nontrivial
  have hQ1 : Q.reverse.eval₂ φ t = 0 := by
    let := invertibleOfNonzero (inv_ne_zero ht)
    have := (Polynomial.eval₂_reverse_eq_zero_iff φ t⁻¹ Q).2 hQ0
    rwa [invOf_eq_inv, inv_inv] at this
  have hX : (Polynomial.X ^ (Q.natDegree + 1) : R[X]).Monic := Polynomial.monic_X_pow _
  have hd : Q.reverse.natDegree < (Polynomial.X ^ (Q.natDegree + 1) * P).natDegree := by
    rw [hX.natDegree_mul hP, Polynomial.natDegree_X_pow]
    exact (Nat.lt_succ_of_le Q.reverse_natDegree_le).trans_le (Nat.le_add_right _ _)
  refine ⟨Polynomial.X ^ (Q.natDegree + 1) * P + Q.reverse, (hX.mul hP).add_of_left (Polynomial.degree_lt_degree hd), ?_, ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_zero_reverse, hQ.leadingCoeff, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero,
      zero_add]
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, hQ1, mul_zero, add_zero]

namespace Pre.Setup
variable (s : M.Setup g)

def Vertical (φ : R →+* S) (p v : V n S) : Prop := (M.IsOnCone φ p ∧ ∀ k, lin φ (s.υ k) p = 0) ∧
  v ∈ M.tangent φ p ∧ lin φ s.σ v = 0 ∧ lin φ s.τ v = 0 ∧ ∀ k, lin φ (s.υ k) v = 0

variable {s} {φ : R →+* S} {χ : R →+* T} {α : S →+* T} {p v : V n S}

theorem vertical_comp (h : α.comp φ = χ) : s.Vertical χ (α ∘ p) (α ∘ v) ↔
    ((∀ a, α (eval₂ φ p (M.G a)) = 0) ∧ ∀ k, α (lin φ (s.υ k) p) = 0) ∧
    (∀ a, α (∑ i, eval₂ φ p (pderiv i (M.G a)) * v i) = 0) ∧ α (lin φ s.σ v) = 0 ∧ α (lin φ s.τ v) = 0 ∧
    ∀ k, α (lin φ (s.υ k) v) = 0 := by
  simp only [Vertical, IsOnCone, mem_tangent, map_lin h, map_sum, map_mul, eval₂_comp_left, h, Function.comp_apply]

theorem Vertical.map (h : α.comp φ = χ) (H : s.Vertical φ p v) : s.Vertical χ (α ∘ p) (α ∘ v) := by
  rw [vertical_comp h]
  simp only [Vertical, IsOnCone, mem_tangent] at H
  simp only [H, map_zero, implies_true, and_self]

theorem Vertical.of_map (h : α.comp φ = χ) (hα : Function.Injective α) (H : s.Vertical χ (α ∘ p) (α ∘ v)) : s.Vertical φ p v := by
  rw [vertical_comp h] at H
  simpa only [Vertical, IsOnCone, mem_tangent, map_eq_zero_iff α hα] using H

theorem Vertical.smul (hM : M.IsModel g) (H : s.Vertical φ p v) (c d : S) : s.Vertical φ (c • p) (d • v) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := H
  refine ⟨⟨hM.on_smul c h1, ?_⟩, Submodule.smul_mem _ _ (mem_tangent.2 fun a => ?_), ?_⟩
  · simp [lin_smul, h2]
  · obtain ⟨e, he⟩ := hM.homog a
    simp only [eval₂_smul_of_isHomogeneous he.pderiv, mul_assoc, ← Finset.mul_sum, mem_tangent.1 h3 a, mul_zero]
  · simp [lin_smul, h4, h5, h6]

theorem Vertical.ne_zero {φ : R →+* K} {p v : V n K} (H : s.Vertical φ p v) (hp : p ≠ 0) (hv : v ≠ 0) :
    lin φ s.σ p * lin φ s.τ p ≠ 0 := fun h =>
  hv ((s.pencil K φ p hp H.1.1 H.1.2).2.2 h v H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2)

theorem Vertical.isUnit [IsLocalRing S] (H : s.Vertical φ p v) (hp : IsLocalRing.residue S ∘ p ≠ 0)
    (hv : IsLocalRing.residue S ∘ v ≠ 0) : IsUnit (lin φ s.σ p) ∧ IsUnit (lin φ s.τ p) := by
  have e : (IsLocalRing.residue S).comp φ = (IsLocalRing.residue S).comp φ := rfl
  have H2 := (H.map e).ne_zero hp hv
  rwa [← map_lin e, ← map_lin e, ← map_mul, IsLocalRing.residue_ne_zero_iff_isUnit, IsUnit.mul_iff] at H2

theorem Vertical.mem_valuationSubring (hM : M.IsModel g) {φ : R →+* K} {p v : V n K} (H : s.Vertical φ p v)
    (hp : lin φ s.σ p = 1) (hp0 : p ≠ 0) (hv : v ≠ 0) (O : ValuationSubring K) (hO : ∀ r, φ r ∈ O) :
    lin φ s.τ p ∈ O ∧ (lin φ s.τ p)⁻¹ ∈ O := by
  obtain ⟨c, q, hq, hq0⟩ := exists_primitive O hp0
  obtain ⟨d, w, hw, hw0⟩ := exists_primitive O hv
  obtain ⟨ψ, e⟩ : ∃ ψ : R →+* O, O.subtype.comp ψ = φ := ⟨φ.codRestrict O hO, RingHom.ext fun _ => rfl⟩
  have H1 : s.Vertical ψ q w := .of_map e Subtype.val_injective (by rw [hq, hw]; exact H.smul hM c d)
  obtain ⟨H2, H3⟩ := H1.isUnit hq0 hw0
  have e' (l) : ((lin ψ l q : O) : K) = c * lin φ l p := by rw [← lin_smul, ← hq]; exact map_lin e l q
  rw [O.valuation_eq_one_iff, e'] at H2 H3
  rw [hp, mul_one] at H2
  rw [map_mul, H2, one_mul] at H3
  constructor
  · rw [← O.valuation_le_one_iff, H3]
  · rw [← O.valuation_le_one_iff, map_inv₀, H3, inv_one]

theorem Vertical.exists_monic (hM : M.IsModel g) {φ : R →+* K} {p v : V n K} (H : s.Vertical φ p v) (hp : lin φ s.σ p = 1)
    (hv : v ≠ 0) : ∃ δ : R[X], δ.Monic ∧ δ.coeff 0 = 1 ∧ δ.eval₂ φ (lin φ s.τ p) = 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [lin] at hp
  have key := H.mem_valuationSubring hM hp hp0 hv
  exact exists_monic_coeff_zero φ (right_ne_zero_of_mul (H.ne_zero hp0 hv))
    (isIntegralElem_of_valuationSubring φ fun O hO => (key O hO).1) (isIntegralElem_of_valuationSubring φ fun O hO => (key O hO).2)

variable (s)

def annihilator : Ideal (MvPolynomial (Fin (n + 1)) R) where
  carrier := {a | ∀ i, ∃ F : MvPolynomial (Fin (n + 1)) R, ∀ (S : Type) [CommRing S] (φ : R →+* S) (p v : V n S), s.IsOnAffineCurve φ p →
    v ∈ M.tangent φ p → lin φ s.σ v = 0 → (∀ k, lin φ (s.υ k) v = 0) → eval₂ φ p a * v i = eval₂ φ p F * lin φ s.τ v}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' ha hb i := by
    obtain ⟨F, hF⟩ := ha i
    obtain ⟨G, hG⟩ := hb i
    exact ⟨F + G, fun S _ φ p v a b c d => by rw [eval₂_add, eval₂_add, add_mul, add_mul, hF S φ p v a b c d, hG S φ p v a b c d]⟩
  smul_mem' c a ha i := by
    obtain ⟨F, hF⟩ := ha i
    exact ⟨c * F, fun S _ φ p v a b c d => by rw [smul_eq_mul, eval₂_mul, eval₂_mul, mul_assoc, mul_assoc, hF S φ p v a b c d]⟩

theorem mem_annihilator {a} (h : ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S), s.IsOnAffineCurve φ p → eval₂ φ p a = 0) :
    a ∈ s.annihilator := fun _ => ⟨0, fun S _ φ p _ a _ _ _ => by simp [h S φ p a]⟩

def jacobian : Matrix (Option (Fin M.k ⊕ Option (Fin (g - 1)))) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R) := Matrix.of fun r i =>
  r.elim (C (s.τ i)) (Sum.elim (fun a => pderiv i (M.G a)) fun k => C (k.elim s.σ s.υ i))

theorem jacobian_none (φ : R →+* S) (p v : V n S) : (s.jacobian.map (eval₂Hom φ p) *ᵥ v) none = lin φ s.τ v := by
  simp [jacobian, lin, Matrix.mulVec, dotProduct]

theorem jacobian_some (φ : R →+* S) (p v : V n S) : (∀ r, (s.jacobian.map (eval₂Hom φ p) *ᵥ v) (some r) = 0) ↔
    v ∈ M.tangent φ p ∧ lin φ s.σ v = 0 ∧ ∀ k, lin φ (s.υ k) v = 0 := by
  simp [jacobian, lin, Matrix.mulVec, dotProduct, mem_tangent, Option.forall]

theorem det_mem_annihilator (j) : (s.jacobian.submatrix j id).det ∈ s.annihilator := fun i => by
  classical
  refine ⟨∑ r, if j r = none then (s.jacobian.submatrix j id).adjugate i r else 0, fun S _ φ p v _ a b c => ?_⟩
  have h0 := (s.jacobian_some φ p v).2 ⟨a, b, c⟩
  have h1 := congrArg (fun A => (A.map (eval₂Hom φ p) *ᵥ v) i) (adjugate_mul (s.jacobian.submatrix j id))
  simp only [Matrix.map_mul, ← mulVec_mulVec] at h1
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite (eval₂ φ p)]
  · rw [eval₂_sum, Finset.sum_mul]
    change ∑ r, eval₂ φ p ((s.jacobian.submatrix j id).adjugate i r) * (s.jacobian.map (eval₂Hom φ p) *ᵥ v) (j r) = _
    refine Finset.sum_congr rfl fun r _ => ?_
    cases j r with
    | none => rw [jacobian_none, if_pos rfl]
    | some r => rw [h0, if_neg (by simp), eval₂_zero, mul_zero, zero_mul]

end Pre.Setup

theorem hasDelta_of (hM : M.IsModel g) : HasDelta M g := fun s => by
  let Δ : Submonoid R[X] :=
    { carrier := {δ | δ.Monic ∧ δ.coeff 0 = 1}
      one_mem' := ⟨Polynomial.monic_one, by simp⟩
      mul_mem' := fun a b => ⟨a.1.mul b.1, by simp [a.2, b.2]⟩ }
  have ev (S : Type) [CommRing S] (φ : R →+* S) (p : V n S) (δ : R[X]) :
      eval₂Hom φ p (Polynomial.eval₂RingHom C (linearFormPolynomial₂ s.τ) δ) = δ.eval₂ φ (lin φ s.τ p) := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, eval₂Hom_comp_C, coe_eval₂Hom, eval_linearFormPolynomial₂]
  by_cases h : Disjoint (s.annihilator : Set (MvPolynomial (Fin (n + 1)) R)) (Δ.map (Polynomial.eval₂RingHom C (linearFormPolynomial₂ s.τ)))
  · exfalso
    obtain ⟨𝔭, _, h1, h2⟩ := Ideal.exists_le_prime_disjoint _ _ h
    let φ := (algebraMap (MvPolynomial (Fin (n + 1)) R) 𝔭.ResidueField).comp C
    let p := algebraMap (MvPolynomial (Fin (n + 1)) R) 𝔭.ResidueField ∘ X
    have e (a) : eval₂Hom φ p a = 0 ↔ a ∈ 𝔭 := by
      rw [coe_eval₂Hom, ← eval₂_comp_left, eval₂_eta, Ideal.algebraMap_residueField_eq_zero]
    have e1 (a) h : eval₂ φ p a = 0 := (e a).2 (h1 (s.mem_annihilator h))
    have hv : ¬ ∀ v, s.jacobian.map (eval₂Hom φ p) *ᵥ v = 0 → v = 0 := fun hv => by
      obtain ⟨j, hj⟩ := exists_det_submatrix_ne_zero _ hv
      have := (e _).2 (h1 (s.det_mem_annihilator j))
      rw [RingHom.map_det] at this
      exact hj this
    push Not at hv
    obtain ⟨v, hv, hv0⟩ := hv
    have h3 := (s.jacobian_some φ p v).1 fun r => congrFun hv _
    have H : s.Vertical φ p v := ⟨⟨fun a => e1 _ fun _ _ _ _ h => h.1 a, fun k => by
      rw [← eval_linearFormPolynomial₂]; exact e1 _ fun _ _ _ _ h => by rw [eval_linearFormPolynomial₂, h.2.2]⟩, h3.1, h3.2.1,
      (s.jacobian_none φ p v).symm.trans (congrFun hv _), h3.2.2⟩
    have hp := e1 (linearFormPolynomial₂ s.σ - 1) fun _ _ _ _ h => by rw [eval₂_sub, eval_linearFormPolynomial₂, h.2.1, eval₂_one, sub_self]
    rw [eval₂_sub, eval_linearFormPolynomial₂, eval₂_one, sub_eq_zero] at hp
    obtain ⟨δ, d1, d2, d3⟩ := H.exists_monic hM hp hv0
    exact Set.disjoint_left.1 h2 ((e _).1 ((ev _ φ p δ).trans d3)) ⟨δ, ⟨d1, d2⟩, rfl⟩
  · obtain ⟨_, h1, δ, h2, rfl⟩ := Set.not_disjoint_iff.1 h
    refine ⟨δ, h2.1, h2.2 ▸ isUnit_one, fun i => ?_⟩
    obtain ⟨F, hF⟩ := h1 i
    exact ⟨F, fun S _ φ p v a b c d => ev S φ p δ ▸ hF S φ p v a b c d⟩

end AbelianMotives.ClassicalResults₂.Cv
