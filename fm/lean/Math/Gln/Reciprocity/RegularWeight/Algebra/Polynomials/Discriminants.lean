import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib
section

open Polynomial

namespace FramedDeformation.MonicDiscriminantMap

theorem res_deriv_monic {R : Type} [CommRing R] {p : R[X]} (hp : p.Monic) (h0 : 0 < p.degree) :
    resultant p (derivative p) p.natDegree (p.natDegree - 1) =
      (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.discr := by
  rw [resultant_deriv h0, hp.leadingCoeff, mul_one]

theorem neg_one_pow_cancel {R : Type} [CommRing R] (k : ℕ) {a b : R}
    (h : (-1) ^ k * a = (-1) ^ k * b) : a = b := by
  have hu : ((-1 : R) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  calc a = ((-1 : R) ^ k * (-1) ^ k) * a := by rw [hu, one_mul]
    _ = (-1) ^ k * ((-1) ^ k * a) := by ring
    _ = (-1) ^ k * ((-1) ^ k * b) := by rw [h]
    _ = ((-1 : R) ^ k * (-1) ^ k) * b := by ring
    _ = b := by rw [hu, one_mul]

theorem discr_map_monic {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X])
    (hp : p.Monic) : (p.map f).discr = f p.discr := by
  nontriviality S
  have hR : Nontrivial R := f.domain_nontrivial
  have hdeg : (p.map f).natDegree = p.natDegree := hp.natDegree_map f
  by_cases hn : p.natDegree = 0
  · have h1 : p = 1 := eq_one_of_monic_natDegree_zero hp hn
    subst h1
    rw [Polynomial.map_one, show (1 : S[X]) = C 1 from C_1.symm,
      show (1 : R[X]) = C 1 from C_1.symm, discr_C, discr_C, map_one]
  · have h0 : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
    have hm : (p.map f).Monic := hp.map f
    have h0' : 0 < (p.map f).degree := by
      rw [← natDegree_pos_iff_degree_pos, hdeg]; exact Nat.pos_of_ne_zero hn
    have e1 := res_deriv_monic hm h0'
    have e2 := res_deriv_monic hp h0
    rw [derivative_map, hdeg, resultant_map_map, e2, map_mul, map_pow, map_neg, map_one] at e1
    exact (neg_one_pow_cancel _ e1).symm

end FramedDeformation.MonicDiscriminantMap
end
section

open Polynomial

namespace FramedDeformation.DiscriminantSeparability

theorem res_deg_fix {F : Type} [Field F] {p : F[X]} (hp : p.Monic) :
    resultant p (derivative p) p.natDegree (p.natDegree - 1) = resultant p (derivative p) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le p)
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, hp.coeff_natDegree, one_pow, one_mul]

theorem discr_eq_zero_iff {F : Type} [Field F] {p : F[X]} (hp : p.Monic) :
    p.discr = 0 ↔ ¬ IsCoprime p (derivative p) := by
  by_cases hn : p.natDegree = 0
  · have h1 : p = 1 := eq_one_of_monic_natDegree_zero hp hn
    subst h1
    rw [show (1 : F[X]) = C 1 from C_1.symm, discr_C]
    simp [isCoprime_one_left]
  · have h0 : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
    have e := FramedDeformation.MonicDiscriminantMap.res_deriv_monic hp h0
    rw [res_deg_fix hp] at e
    have hz := (resultant_eq_zero_iff (f := p) (g := derivative p))
    have hs : ((-1 : F) ^ (p.natDegree * (p.natDegree - 1) / 2)) ≠ 0 := by simp
    constructor
    · intro hd
      rw [hd, mul_zero] at e
      exact (hz.mp e).2
    · intro hc
      have : resultant p (derivative p) = 0 := hz.mpr ⟨Or.inl hp.ne_zero, hc⟩
      rw [this] at e
      exact (mul_eq_zero.mp e.symm).resolve_left hs

end FramedDeformation.DiscriminantSeparability
end
section

open Polynomial

namespace FramedDeformation.DiscriminantScaling

theorem charpoly_smul {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (c : F)
    (hc : c ≠ 0) : (c • A).charpoly = C (c ^ n) * (A.charpoly).comp (C c⁻¹ * X) := by
  have hm : Matrix.charmatrix (c • A) =
      (C c : F[X]) • (compRingHom (C c⁻¹ * X)).mapMatrix (Matrix.charmatrix A) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply, sub_comp, X_comp,
        C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.smul_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply, neg_comp,
        C_comp, mul_neg, C_mul]
  rw [Matrix.charpoly, hm, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin, ← C_pow,
    coe_compRingHom_apply, Matrix.charpoly]

theorem coprime_scale {F : Type} [Field F] (r : F[X]) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsCoprime r (derivative r)) :
    IsCoprime (C b * r.comp (C a * X)) (derivative (C b * r.comp (C a * X))) := by
  rw [derivative_C_mul, derivative_comp, derivative_C_mul_X,
    isCoprime_mul_unit_left (isUnit_C.mpr hb.isUnit),
    isCoprime_mul_unit_left_right (isUnit_C.mpr ha.isUnit)]
  simpa only [coe_compRingHom_apply] using h.map (compRingHom (C a * X))

theorem coprime_smul {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (c : F)
    (hc : c ≠ 0) (h : IsCoprime A.charpoly (derivative A.charpoly)) :
    IsCoprime (c • A).charpoly (derivative (c • A).charpoly) := by
  rw [charpoly_smul A c hc]
  exact coprime_scale _ _ _ (inv_ne_zero hc) (pow_ne_zero _ hc) h

theorem discr_smul_zero {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (c : F)
    (hc : c ≠ 0) (h : A.charpoly.discr = 0) : (c • A).charpoly.discr = 0 := by
  rw [FramedDeformation.DiscriminantSeparability.discr_eq_zero_iff (Matrix.charpoly_monic _)] at h ⊢
  intro hco
  apply h
  have e : A = c⁻¹ • (c • A) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact coprime_smul _ _ (inv_ne_zero hc) hco

end FramedDeformation.DiscriminantScaling
end
section

open Polynomial

noncomputable section
namespace FramedDeformation.DiscriminantCharpolyMap

def sDer {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) : Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) R :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
    (fun j ↦ if ↑j = n - 2 then 1 else (if ↑j = 2 * n - 2 then (n : R) else 0))

theorem discr_eq_sDer {R : Type*} [CommRing R] (f : R[X]) :
    f.discr = (sDer f.natDegree f).det * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) := rfl

theorem sDer_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    sDer n (f.map φ) = φ.mapMatrix (sDer n f) := by
  unfold sDer
  by_cases hn : n = 0
  · subst hn; ext i j; simp
  · rw [dif_neg hn, dif_neg hn, derivative_map, sylvester_map_map]
    ext i j
    simp only [Matrix.updateRow_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp

theorem discr_map_of_natDegree {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X])
    (h : (f.map φ).natDegree = f.natDegree) : (f.map φ).discr = φ f.discr := by
  rw [discr_eq_sDer, discr_eq_sDer, h, sDer_map, ← RingHom.map_det]
  simp

theorem discr_charpoly_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S]
    {n : ℕ} (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map φ).charpoly.discr = φ M.charpoly.discr := by
  rw [Matrix.charpoly_map, discr_map_of_natDegree]
  rw [← Matrix.charpoly_map]
  simp

end FramedDeformation.DiscriminantCharpolyMap
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.KernelCoordinateSelection

def sel (F : Type*) [Zero F] [One F] {ι : Type*} {z : ℕ} (pos : Fin z → ι) : Matrix (Fin z) ι F :=
  Matrix.of fun k p => if p = pos k then 1 else 0

theorem selectionMatrix_mulVec₂ {F : Type*} [CommRing F] {ι : Type*} [Fintype ι] {z : ℕ} (pos : Fin z → ι) (v : ι → F) :
    sel F pos *ᵥ v = fun k => v (pos k) := by
  funext k; simp [sel, Matrix.mulVec, dotProduct]

theorem selectionMatrix_map₃ {F G : Type*} [CommRing F] [CommRing G] (f : F →+* G) {ι : Type*} {z : ℕ} (pos : Fin z → ι) :
    (sel F pos).map f = sel G pos := by
  ext k p; simp [sel, apply_ite f]

def good {F : Type*} [Field F] {ι : Type*} [Fintype ι] (M : Matrix ι ι F) (S : Finset ι) : Prop :=
  ∀ t : ι → F, ∃ w, M *ᵥ w = 0 ∧ ∀ p ∈ S, w p = t p

theorem exists_good {F : Type*} [Field F] {ι : Type*} [Fintype ι] (M : Matrix ι ι F) :
    ∃ S, good M S ∧ ∀ v, M *ᵥ v = 0 → (∀ p ∈ S, v p = 0) → v = 0 := by
  have hne : (Finset.univ.filter (good M)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ⟨0, by simp, by simp⟩⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hSg : good M S := (Finset.mem_filter.1 hS).2
  refine ⟨S, hSg, fun v hv h0 => ?_⟩
  by_contra hne0
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hc; exact hne0 (funext fun x => by by_contra h; exact hc ⟨x, h⟩)
  have hpS : p ∉ S := fun h => hp (h0 p h)
  have hg : good M (insert p S) := by
    intro t
    obtain ⟨w, hw, hwt⟩ := hSg t
    refine ⟨w + ((t p - w p) / v p) • v, ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, hv, smul_zero, add_zero]
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      · simp [hwt r hr, h0 r hr]
  have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  rw [Finset.card_insert_of_notMem hpS] at this
  omega

theorem exists_coords {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) :
    ∃ (z : ℕ) (pos : Fin z → ι) (R : Matrix ι (Fin z) F) (T : Matrix ι (ι ⊕ Fin z) F),
      M * R = 0 ∧ sel F pos * R = 1 ∧ T * Matrix.fromRows M (sel F pos) = 1 := by
  obtain ⟨S, hSg, hinj⟩ := exists_good M
  let e := S.equivFin
  let pos : Fin S.card → ι := fun k => (e.symm k).1
  have hpos : ∀ k, pos k ∈ S := fun k => (e.symm k).2
  have hposi : Function.Injective pos := fun a b h => e.symm.injective (Subtype.ext h)
  choose w hw hwt using fun k => hSg (fun p => if p = pos k then (1 : F) else 0)
  refine ⟨S.card, pos, Matrix.of fun p k => w k p, ?_⟩
  have hst : ∀ v, Matrix.fromRows M (sel F pos) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [Matrix.fromRows_mulVec] at hv
    have h1 : M *ᵥ v = 0 := by
      funext p; have := congrFun hv (Sum.inl p); simpa using this
    have h2 : ∀ k, v (pos k) = 0 := by
      intro k; have := congrFun hv (Sum.inr k); simpa [selectionMatrix_mulVec₂] using this
    refine hinj v h1 fun p hp => ?_
    have := h2 (e ⟨p, hp⟩)
    simpa [pos] using this
  have hker : LinearMap.ker (Matrix.fromRows M (sel F pos)).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv; exact hst v hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' g, ?_, ?_, ?_⟩
  · ext p k
    have := congrFun (hw k) p
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · ext k k'
    simp only [sel, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
    rw [hwt k' (pos k) (hpos k)]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, hposi.ne h]
  · rw [← LinearMap.toMatrix'_toLin' (Matrix.fromRows M (sel F pos)), ← LinearMap.toMatrix'_comp]
    rw [Matrix.toLin'_apply', hg, LinearMap.toMatrix'_id]

end FramedDeformation.KernelCoordinateSelection
end
end
section

open scoped Classical

noncomputable section
namespace FramedDeformation.ClearDenominatorsEval

theorem clear_den {σ : Type*} (Q : MvPolynomial σ ℚ) :
    ∃ (P : MvPolynomial σ ℤ) (D : ℕ), D ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (D : ℚ) * Q := by
  let D : ℕ := ∏ m ∈ Q.support, (Q.coeff m).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => (Q.coeff m).den_nz
  let k : (σ →₀ ℕ) → ℤ := fun m => ((D / (Q.coeff m).den : ℕ) : ℤ) * (Q.coeff m).num
  have hk : ∀ m ∈ Q.support, (k m : ℚ) = D * Q.coeff m := by
    intro m hm
    have hdv : (Q.coeff m).den ∣ D := Finset.dvd_prod_of_mem _ hm
    have hden : ((Q.coeff m).den : ℚ) ≠ 0 := by exact_mod_cast (Q.coeff m).den_nz
    simp only [k, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdv hden]
    conv_rhs => rw [← Rat.num_div_den (Q.coeff m)]
    field_simp
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (k m), D, hD, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', apply_ite]
  split_ifs with hm
  · exact hk m hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]; simp

theorem eval_clear {σ : Type*} (Q : MvPolynomial σ ℚ) (P : MvPolynomial σ ℤ) (D : ℕ)
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (D : ℚ) * Q)
    (K : Type*) [Field K] [CharZero K] (v : σ → K) :
    MvPolynomial.aeval v P = (D : K) * MvPolynomial.eval₂ (Rat.castHom K) v Q := by
  have h1 : MvPolynomial.aeval v P = MvPolynomial.eval₂ (Rat.castHom K) v
      (MvPolynomial.map (Int.castRingHom ℚ) P) := by
    rw [MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  rw [h1, h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  simp

end FramedDeformation.ClearDenominatorsEval
end
end
section

open Polynomial

noncomputable section
namespace FramedDeformation.DiscriminantSeparability₂

theorem discr_ne_zero {K : Type} [Field K] [CharZero K] {m : ℕ} (v : Fin m → K)
    (hv : Function.Injective v) : (∏ a, (X - C (v a))).discr ≠ 0 := by
  set f : K[X] := ∏ a, (X - C (v a)) with hf
  have hmon : f.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (v a)
  have hdeg : f.natDegree = m := by
    rw [hf, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (v a)]
    simp
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have : f = C 1 := by simp [hf]
    rw [this, discr_C]; exact one_ne_zero
  · have hsep : f.Separable := separable_prod_X_sub_C_iff.2 hv
    have hd : 0 < f.degree := by
      rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hpos
    have hr := resultant_deriv hd
    have hne : resultant f (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
      have := resultant_ne_zero f (derivative f) hsep
      rwa [natDegree_derivative] at this
    rw [hr, hmon.leadingCoeff, mul_one] at hne
    exact right_ne_zero_of_mul hne

end FramedDeformation.DiscriminantSeparability₂
end
end
section

open scoped Matrix TensorProduct

noncomputable section
namespace FramedDeformation.LeibnizDeterminantOfEndomorphisms

section Gen
variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

def leibnizDetEnd {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → Module.End R M) : Module.End R M :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) • ((Finset.univ.toList).map fun i => f (σ i) i).prod)

theorem sc_list {ι : Type} (W : Submodule A (A ⊗[R] M)) (f : ι → Module.End R M) (c : ι → A)
    (hf : ∀ i, ∀ w ∈ W, (f i).baseChange A w = c i • w) (L : List ι) :
    ∀ w ∈ W, ((L.map f).prod).baseChange A w = (L.map c).prod • w := by
  induction L with
  | nil => intro w _; simp [LinearMap.baseChange_one]
  | cons a L ih =>
    intro w hw
    rw [List.map_cons, List.prod_cons, LinearMap.baseChange_mul, Module.End.mul_apply, ih w hw,
      LinearMap.map_smul, hf a w hw, List.map_cons, List.prod_cons, smul_smul, mul_comm]

theorem baseChange_eq_baseChangeHom (f : Module.End R M) : f.baseChange A = Module.End.baseChangeHom R A M f := rfl

theorem leibnizDetEnd_baseChange_eq_det_smul {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule A (A ⊗[R] M))
    (f : ι → ι → Module.End R M) (c : ι → ι → A) (hf : ∀ i j, ∀ w ∈ W, (f i j).baseChange A w = c i j • w) :
    ∀ w ∈ W, (leibnizDetEnd f).baseChange A w = (Matrix.of c).det • w := by
  intro w hw
  rw [baseChange_eq_baseChangeHom, leibnizDetEnd, map_sum, LinearMap.sum_apply, Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, ← baseChange_eq_baseChangeHom, sc_list W (fun i => f (σ i) i) (fun i => c (σ i) i)
    (fun i => hf (σ i) i) _ w hw, Units.smul_def, smul_assoc, Finset.prod_map_toList]
  simp only [Matrix.of_apply]

def EndDivisibleBy (c : R) (f : Module.End R M) : Prop := ∀ v, ∃ v', f v = c • v'

theorem kl_zero (c : R) : EndDivisibleBy c (0 : Module.End R M) := fun _ => ⟨0, by simp⟩

theorem kl_add {c : R} {f g : Module.End R M} (hf : EndDivisibleBy c f) (hg : EndDivisibleBy c g) : EndDivisibleBy c (f + g) := by
  intro v
  obtain ⟨a, ha⟩ := hf v
  obtain ⟨b, hb⟩ := hg v
  exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, smul_add]⟩

theorem kl_zsmul {c : R} {f : Module.End R M} (n : ℤ) (hf : EndDivisibleBy c f) : EndDivisibleBy c (n • f) := by
  intro v
  obtain ⟨a, ha⟩ := hf v
  exact ⟨n • a, by rw [LinearMap.smul_apply, ha, smul_comm]⟩

theorem kl_mul_right {c : R} {f : Module.End R M} (g : Module.End R M) (hf : EndDivisibleBy c f) : EndDivisibleBy c (f * g) :=
  fun v => hf (g v)

theorem kl_mul_left {c : R} {f : Module.End R M} (g : Module.End R M) (hf : EndDivisibleBy c f) : EndDivisibleBy c (g * f) := by
  intro v
  obtain ⟨a, ha⟩ := hf v
  exact ⟨g a, by rw [Module.End.mul_apply, ha, LinearMap.map_smul]⟩

theorem kl_list {c : R} {ι : Type} (f g : ι → Module.End R M) (h : ∀ i, EndDivisibleBy c (f i - g i)) (L : List ι) :
    EndDivisibleBy c ((L.map f).prod - (L.map g).prod) := by
  induction L with
  | nil => simpa using kl_zero c
  | cons a L ih =>
    have e : (List.map f (a :: L)).prod - (List.map g (a :: L)).prod =
        (f a - g a) * (L.map f).prod + g a * ((L.map f).prod - (L.map g).prod) := by
      simp only [List.map_cons, List.prod_cons, sub_mul, mul_sub]; abel
    rw [e]
    exact kl_add (kl_mul_right _ (h a)) (kl_mul_left _ ih)

theorem endDivisibleBy_leibnizDetEnd_sub {c : R} {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ι → Module.End R M)
    (h : ∀ i j, EndDivisibleBy c (f i j - g i j)) : EndDivisibleBy c (leibnizDetEnd f - leibnizDetEnd g) := by
  rw [leibnizDetEnd, leibnizDetEnd, ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ (EndDivisibleBy c) (fun _ _ => kl_add) (kl_zero c) fun σ _ => ?_
  rw [← smul_sub]
  exact kl_zsmul _ (kl_list _ _ (fun i => h (σ i) i) _)

theorem alg_det {S : Type} [CommRing S] [Algebra R S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : S →ₐ[R] Module.End R M) (p : ι → ι → S) : α (Matrix.of p).det = leibnizDetEnd fun i j => α (p i j) := by
  rw [Matrix.det_apply, map_sum, leibnizDetEnd]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, ← Finset.prod_map_toList, map_list_prod, List.map_map]
  rfl

theorem one_tmul_inj [Module.Flat R M] (h : Function.Injective (algebraMap R A)) :
    Function.Injective (fun v : M => (1 : A) ⊗ₜ[R] v) := by
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := M) (Algebra.linearMap R A) h
  intro v w hvw
  apply (TensorProduct.lid R M).symm.injective
  apply hi
  simpa using hvw

end Gen
end FramedDeformation.LeibnizDeterminantOfEndomorphisms
end
end
