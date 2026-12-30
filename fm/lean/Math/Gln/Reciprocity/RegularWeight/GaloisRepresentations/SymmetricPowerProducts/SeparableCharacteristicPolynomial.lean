import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.ForMathlib.Compatibility.MemLp
section

open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SeparabilityPolynomial

theorem univ_eval {F : Type} [Field F] (m : ℕ) (x : Matrix (Fin m) (Fin m) F) :
    (Matrix.charpoly.univ F (Fin m)).map (MvPolynomial.eval fun q : Fin m × Fin m => x q.1 q.2) = x.charpoly := by
  have h := Matrix.charpoly.univ_map_eval₂Hom (R := F) (n := Fin m) (f := RingHom.id F) (M := fun q : Fin m × Fin m => x q.1 q.2)
  have hx : Matrix.of (Function.curry fun q : Fin m × Fin m => x q.1 q.2) = x := by
    ext i j; rfl
  rw [hx] at h
  exact h

theorem res_deg {F : Type} [Field F] (m : ℕ) (x : Matrix (Fin m) (Fin m) F) :
    resultant x.charpoly (derivative x.charpoly) m (m - 1) = resultant x.charpoly (derivative x.charpoly) := by
  have hdeg : x.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hd' : (derivative x.charpoly).natDegree ≤ m - 1 := by
    have := natDegree_derivative_le x.charpoly
    rwa [hdeg] at this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
  have hc : x.charpoly.coeff m = 1 := by
    have := (Matrix.charpoly_monic x).coeff_natDegree
    rwa [hdeg] at this
  rw [hk, resultant_add_right_deg x.charpoly (derivative x.charpoly) m _ k le_rfl, hc, one_pow, one_mul,
    hdeg]

theorem separable_charpoly_symProduct : DeRhamReciprocity.F.SeparableCharpolyDetector := by
  intro F _ m
  refine ⟨resultant (Matrix.charpoly.univ F (Fin m)) (derivative (Matrix.charpoly.univ F (Fin m))) m (m - 1), fun x => ?_⟩
  rw [← resultant_map_map, ← derivative_map, univ_eval, res_deg, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic x), separable_def]

end DeRhamReciprocity.F.SeparabilityPolynomial
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap

def phi {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) : Matrix (Fin D) (Fin D) F :=
  fun u v => ∏ t, symMat (k t) (y t) (e u t) (e v t)

def SymMul : Prop := ∀ (A : Type) [CommRing A] (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) A),
  symMat k (x * y) = symMat k x * symMat k y
def SymSpan1 : Prop := ∀ (F : Type) [Field F] [CharZero F] (k : ℕ),
  Submodule.span F (Set.range fun y : Matrix (Fin 2) (Fin 2) F => symMat k y) = ⊤
def SymSep : Prop := ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (s D : ℕ) (k : Fin s → ℕ)
  (e : Fin D ≃ ∀ t, Fin (k t + 1)), (∃ t, ¬ 2 ∣ k t) → ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det ≠ 0) →
  ∀ T : Finset F, ∃ z : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (z t).det = 1) ∧ (phi k e (y * z)).charpoly.Separable ∧
    ∀ t ∈ T, ¬ (phi k e (y * z)).charpoly.IsRoot t

end DeRhamReciprocity.F.SymPowerTensorMap
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorBasics
open DeRhamReciprocity.F.SymPowerTensorMap

theorem symMat_map' {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) :
    (symMat k x).map f = symMat k (x.map f) := by
  ext i j
  simp only [Matrix.map_apply, symMat]
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

theorem symMat_one' {A : Type} [CommRing A] (k : ℕ) : symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem lin_smul {A : Type} [CommRing A] (c a b : A) : C (c * a) + C (c * b) * X = C c * (C a + C b * X) := by
  simp only [C_mul]; ring

theorem symMat_smul {A : Type} [CommRing A] (k : ℕ) (c : A) (x : Matrix (Fin 2) (Fin 2) A) :
    symMat k (c • x) = c ^ k • symMat k x := by
  ext i j
  simp only [symMat, Matrix.smul_apply, smul_eq_mul, lin_smul, mul_pow]
  have hj : k - j.val + j.val = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)
  rw [show C c ^ (k - j.val) * (C (x 0 0) + C (x 1 0) * X) ^ (k - j.val) * (C c ^ j.val * (C (x 0 1) + C (x 1 1) * X) ^ j.val)
      = C (c ^ k) * ((C (x 0 0) + C (x 1 0) * X) ^ (k - j.val) * (C (x 0 1) + C (x 1 1) * X) ^ j.val) by
    rw [show c ^ k = c ^ (k - j.val) * c ^ j.val by rw [← pow_add, hj], C_mul, C_pow, C_pow]; ring]
  rw [coeff_C_mul]

variable {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

theorem phi_mul (hm : SymMul) (y z : Fin s → Matrix (Fin 2) (Fin 2) F) : phi k e (y * z) = phi k e y * phi k e z := by
  have hm' : ∀ t, symMat (k t) (y t * z t) = symMat (k t) (y t) * symMat (k t) (z t) := fun t => hm F _ _ _
  ext u w
  simp only [phi, Matrix.mul_apply, Pi.mul_apply, hm']
  rw [Fintype.prod_sum, ← e.sum_comp]
  simp only [Finset.prod_mul_distrib]

theorem phi_one : phi k e (1 : Fin s → Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext u v
  simp only [phi, Pi.one_apply, symMat_one', Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem phi_smul (c : F) (y : Fin s → Matrix (Fin 2) (Fin 2) F) :
    phi k e (fun t => if t = t then c • y t else y t) = c ^ (∑ t, k t) • phi k e y := by
  ext u v
  simp only [phi, if_true, symMat_smul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end DeRhamReciprocity.F.SymPowerTensorBasics
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorSpan
open DeRhamReciprocity.F.SymPowerTensorMap

variable {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

def psi (a : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) : Matrix (Fin D) (Fin D) F :=
  fun u v => ∏ t, a t (e u t) (e v t)

theorem psi_update (a : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) (t0 : Fin s)
    (b : Matrix (Fin (k t0 + 1)) (Fin (k t0 + 1)) F) (u v : Fin D) :
    psi k e (Function.update a t0 b) u v = b (e u t0) (e v t0) * ∏ t ∈ Finset.univ.erase t0, a t (e u t) (e v t) := by
  unfold psi
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

def productLinearInFactor (a : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) (t0 : Fin s) :
    Matrix (Fin (k t0 + 1)) (Fin (k t0 + 1)) F →ₗ[F] Matrix (Fin D) (Fin D) F where
  toFun b := psi k e (Function.update a t0 b)
  map_add' b b' := by
    ext u v; simp only [psi_update, Matrix.add_apply, add_mul]
  map_smul' c b := by
    ext u v; simp only [psi_update, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

theorem psi_mem [CharZero F] (hs : SymSpan1) (S : Finset (Fin s)) : ∀ a : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F,
    (∀ t ∉ S, ∃ y, a t = symMat (k t) y) → psi k e a ∈ Submodule.span F (Set.range (phi (F := F) k e)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    choose y hy using fun t => ha t (Finset.notMem_empty t)
    have : psi k e a = phi k e y := by
      ext u v; simp only [psi, phi, hy]
    rw [this]; exact Submodule.subset_span ⟨y, rfl⟩
  | insert t0 S h0 ih =>
    intro a ha
    have hle : Submodule.span F (Set.range fun y : Matrix (Fin 2) (Fin 2) F => symMat (k t0) y) ≤
        (Submodule.span F (Set.range (phi (F := F) k e))).comap (productLinearInFactor k e a t0) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      show psi k e (Function.update a t0 (symMat (k t0) y)) ∈ Submodule.span F (Set.range (phi (F := F) k e))
      apply ih
      intro t ht
      by_cases htt : t = t0
      · subst htt; exact ⟨y, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne htt]; exact ha t (by simp [Finset.mem_insert, htt, ht])
    rw [hs F (k t0)] at hle
    have := hle (Submodule.mem_top (x := a t0))
    simpa [productLinearInFactor, Function.update_eq_self] using this

theorem psi_single (u v : Fin D) :
    psi k e (fun t => Matrix.single (e u t) (e v t) (1 : F)) = Matrix.single u v 1 := by
  ext u' v'
  simp only [psi, Matrix.single_apply]
  by_cases h : u = u' ∧ v = v'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ¬ (e u = e u' ∧ e v = e v') := fun h' => h ⟨e.injective h'.1, e.injective h'.2⟩
    rw [not_and_or] at this
    rcases this with h1 | h1
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg fun h2 => ht h2.1)
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg fun h2 => ht h2.2)

theorem phi_span [CharZero F] (hs : SymSpan1) : Submodule.span F (Set.range (phi (F := F) k e)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
  have h1 : Matrix.single u v (M u v) = M u v • Matrix.single u v (1 : F) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, ← psi_single]
  exact Submodule.smul_mem _ _ (psi_mem k e hs Finset.univ _ fun t ht => absurd (Finset.mem_univ t) ht)

end DeRhamReciprocity.F.SymPowerTensorSpan
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorAssembly
open DeRhamReciprocity.F.SymPowerTensorMap

theorem symPowerProperties_of_mul_span_separable (hm : SymMul) (hs : SymSpan1) (hp : SymSep) : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra := by
  intro F _ _ _ s D k e
  exact ⟨SymPowerTensorBasics.phi_mul k e hm, SymPowerTensorBasics.phi_one k e, SymPowerTensorBasics.phi_smul k e, SymPowerTensorSpan.phi_span k e hs,
    hp F s D k e, fun A _ f k x => SymPowerTensorBasics.symMat_map' f k x⟩

end DeRhamReciprocity.F.SymPowerTensorAssembly
end
end
section

namespace DeRhamReciprocity.F

theorem separable_charpoly_symProduct_holds : SeparableCharpolyDetector := SeparabilityPolynomial.separable_charpoly_symProduct

theorem symPowerProperties_of_components (hm : SymPowerTensorMap.SymMul) (hs : SymPowerTensorMap.SymSpan1) (hp : SymPowerTensorMap.SymSep) : SymmetricPowerBlockAlgebra :=
  SymPowerTensorAssembly.symPowerProperties_of_mul_span_separable hm hs hp

end DeRhamReciprocity.F

end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerMatrixSpan
open DeRhamReciprocity.F.SymPowerTensorMap

theorem coeff_lin_pow {F : Type} [Field F] (b d : F) (n i : ℕ) :
    ((C b + C d * X) ^ n).coeff i = (n.choose i : F) * b ^ (n - i) * d ^ i := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have key : ∀ m ∈ Finset.range (n + 1), ((C d * X) ^ m * C b ^ (n - m) * (n.choose m : F[X])).coeff i
      = if i = m then d ^ m * b ^ (n - m) * (n.choose m : F) else 0 := by
    intro m _
    rw [show (C d * X) ^ m * C b ^ (n - m) * (n.choose m : F[X])
        = C (d ^ m * b ^ (n - m) * (n.choose m : F)) * X ^ m by simp only [C_mul, C_pow, map_natCast]; ring]
    rw [coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
  split_ifs with h
  · ring
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem lagrange_exists_vandermonde_dual_coefficients {F : Type} [Field F] [CharZero F] (k : ℕ) (i0 : Fin (k + 1)) :
    ∃ α : Fin (k + 1) → F, ∀ i : Fin (k + 1),
      ∑ t, α t * ((t : ℕ) : F) ^ (i : ℕ) = if i = i0 then 1 else 0 := by
  set v : Fin (k + 1) → F := fun t => ((t : ℕ) : F)
  have hv : Function.Injective v := fun a b h => Fin.ext (Nat.cast_injective h)
  have hd : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  refine ⟨Pi.single i0 1 ᵥ* (Matrix.vandermonde v)⁻¹, fun i => ?_⟩
  have h1 : (Pi.single i0 1 ᵥ* (Matrix.vandermonde v)⁻¹) ᵥ* Matrix.vandermonde v = Pi.single i0 (1 : F) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.vecMul_one]
  have h2 := congrFun h1 i
  rw [Pi.single_apply] at h2
  rw [← h2]; rfl

variable {F : Type} [Field F]

theorem up_apply (k : ℕ) (a d : F) (i j : Fin (k + 1)) :
    symMat k !![a, 1; 0, d] i j = (j.val.choose i.val : F) * a ^ (Fin.rev j : ℕ) * d ^ (i : ℕ) := by
  have e : symMat k !![a, 1; 0, d] i j = ((C a + C 0 * X) ^ (k - j.val) * (C 1 + C d * X) ^ j.val).coeff i.val := rfl
  rw [e, C_0, zero_mul, add_zero, ← C_pow, coeff_C_mul, coeff_lin_pow, one_pow, mul_one, Fin.val_rev]
  rw [show k + 1 - (j.val + 1) = k - j.val by omega]; ring

theorem lo_apply (k : ℕ) (a d : F) (i j : Fin (k + 1)) :
    symMat k !![a, 0; 1, d] i j = (if j.val ≤ i.val then ((k - j.val).choose (i.val - j.val) : F) else 0) *
      a ^ (Fin.rev i : ℕ) * d ^ (j : ℕ) := by
  have e : symMat k !![a, 0; 1, d] i j = ((C a + C 1 * X) ^ (k - j.val) * (C 0 + C d * X) ^ j.val).coeff i.val := rfl
  have hi := i.isLt
  rw [e, C_0, zero_add, mul_pow, ← C_pow,
    show ∀ p : F[X], p * (C (d ^ j.val) * X ^ j.val) = C (d ^ j.val) * (p * X ^ j.val) from fun p => by ring,
    coeff_C_mul, coeff_mul_X_pow', Fin.val_rev]
  split_ifs with h
  · rw [coeff_lin_pow, one_pow, mul_one, show k - j.val - (i.val - j.val) = k + 1 - (i.val + 1) by omega]; ring
  · simp

theorem sep {k : ℕ} (S : Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (g : F → F → Matrix (Fin (k + 1)) (Fin (k + 1)) F) (hg : ∀ a d, g a d ∈ S)
    (c : Fin (k + 1) → Fin (k + 1) → F) (P Q : Fin (k + 1) → Fin (k + 1) → Fin (k + 1))
    (h : ∀ a d i j, g a d i j = c i j * a ^ (P i j : ℕ) * d ^ (Q i j : ℕ)) (i0 j0 : Fin (k + 1))
    (hc : c i0 j0 ≠ 0) (hinj : ∀ i j, P i j = P i0 j0 → Q i j = Q i0 j0 → i = i0 ∧ j = j0) [CharZero F] :
    Matrix.single i0 j0 (1 : F) ∈ S := by
  obtain ⟨α, hα⟩ := lagrange_exists_vandermonde_dual_coefficients (F := F) k (P i0 j0)
  obtain ⟨β, hβ⟩ := lagrange_exists_vandermonde_dual_coefficients (F := F) k (Q i0 j0)
  have hM : (c i0 j0)⁻¹ • ∑ t : Fin (k + 1), ∑ s : Fin (k + 1), (α t * β s) • g ((t : ℕ) : F) ((s : ℕ) : F) ∈ S :=
    S.smul_mem _ (S.sum_mem fun t _ => S.sum_mem fun s _ => S.smul_mem _ (hg _ _))
  convert hM using 1
  ext i j
  have e : (∑ t : Fin (k + 1), ∑ s : Fin (k + 1), (α t * β s) • g ((t : ℕ) : F) ((s : ℕ) : F)) i j =
      c i j * ((∑ t, α t * ((t : ℕ) : F) ^ (P i j : ℕ)) * (∑ s, β s * ((s : ℕ) : F) ^ (Q i j : ℕ))) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Matrix.smul_apply, e, hα, hβ, smul_eq_mul, Matrix.single_apply]
  by_cases hij : i = i0 ∧ j = j0
  · obtain ⟨rfl, rfl⟩ := hij; simp [hc]
  · rw [if_neg (fun h' => hij ⟨h'.1.symm, h'.2.symm⟩)]
    by_cases hp : P i j = P i0 j0
    · by_cases hq : Q i j = Q i0 j0
      · exact absurd (hinj i j hp hq) hij
      · simp [hq]
    · simp [hp]

theorem single_mem [CharZero F] (k : ℕ) (i0 j0 : Fin (k + 1)) :
    Matrix.single i0 j0 (1 : F) ∈ Submodule.span F (Set.range fun y : Matrix (Fin 2) (Fin 2) F => symMat k y) := by
  have hi := i0.isLt
  by_cases hl : i0.val ≤ j0.val
  · refine sep _ (fun a d => symMat k !![a, 1; 0, d]) 
      (fun a d => Submodule.subset_span (Set.mem_range_self (f := fun y : Matrix (Fin 2) (Fin 2) F => symMat k y) _))
      (fun i j => (j.val.choose i.val : F)) (fun i j => Fin.rev j) (fun i j => i)
      (fun a d i j => up_apply k a d i j) i0 j0 ?_ ?_
    · exact Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'
    · intro i j hp hq; exact ⟨hq, Fin.rev_injective hp⟩
  · refine sep _ (fun a d => symMat k !![a, 0; 1, d]) 
      (fun a d => Submodule.subset_span (Set.mem_range_self (f := fun y : Matrix (Fin 2) (Fin 2) F => symMat k y) _))
      (fun i j => if j.val ≤ i.val then ((k - j.val).choose (i.val - j.val) : F) else 0)
      (fun i j => Fin.rev i) (fun i j => j) (fun a d i j => lo_apply k a d i j) i0 j0 ?_ ?_
    · have hj : j0.val ≤ i0.val := by omega
      simp only [hj, ↓reduceIte]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    · intro i j hp hq; exact ⟨Fin.rev_injective hp, hq⟩

theorem span_top [CharZero F] (k : ℕ) :
    Submodule.span F (Set.range fun y : Matrix (Fin 2) (Fin 2) F => symMat k y) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [Matrix.matrix_eq_sum_single x]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have hs := Submodule.smul_mem _ (x i j) (single_mem k i j)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at hs

end DeRhamReciprocity.F.SymPowerMatrixSpan
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap

theorem symSpan1_holds : SymSpan1 := by
  intro F _ _ k
  exact DeRhamReciprocity.F.SymPowerMatrixSpan.span_top k

end DeRhamReciprocity.F.SymPowerTensorMap

end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap
namespace SymPowerTensorDiagonal

theorem symMat_diag {F : Type} [Field F] (k : ℕ) (a b : F) :
    symMat k (Matrix.diagonal ![a, b]) = Matrix.diagonal fun j : Fin (k + 1) => a ^ (k - j.val) * b ^ j.val := by
  ext i j
  have h1 : (C a + C (0 : F) * X) ^ (k - j.val) * (C (0 : F) + C b * X) ^ j.val =
      C (a ^ (k - j.val) * b ^ j.val) * X ^ j.val := by
    simp only [map_zero, zero_mul, add_zero, zero_add, mul_pow, C_mul, C_pow, mul_assoc]
  simp only [symMat, Matrix.diagonal_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_ne_one, one_ne_zero, if_true, if_false]
  rw [h1, coeff_C_mul_X_pow]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

theorem phi_diag {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (a b : Fin s → F) :
    phi k e (fun t => Matrix.diagonal ![a t, b t]) =
      Matrix.diagonal fun u => ∏ t, a t ^ (k t - (e u t).val) * b t ^ (e u t).val := by
  ext u v
  simp only [phi, symMat_diag, Matrix.diagonal_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem mono_sub_ne {F : Type} [Field F] {s : ℕ} (m m' : Fin s →₀ ℕ) (c c' : F) (hm : m ≠ m') (hc : c ≠ 0) :
    MvPolynomial.monomial m c - MvPolynomial.monomial m' c' ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff m) h
  rw [CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl,
    if_neg (fun h' => hm h'.symm), sub_zero, CompatibilityTheory.MvPolynomial.coeff_zero] at this
  exact hc this

theorem eval_mono {F : Type} [Field F] {s : ℕ} (g : Fin s → ℕ) (c : F) (x : Fin s → F) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g) c) = c * ∏ t, x t ^ g t := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem term_eq {F : Type} [Field F] (l d : F) (k j : ℕ) (hj : j ≤ k) (hl : l ≠ 0) :
    l ^ (k - j) * (d / l) ^ j * l ^ k = d ^ j * l ^ (2 * (k - j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m - j = m by omega, div_pow, pow_add, two_mul, pow_add]
  field_simp

theorem exists_eval_ne_zero₂ {F : Type} [Field F] [Infinite F] {s : ℕ} (P : MvPolynomial (Fin s) F) (hP : P ≠ 0) :
    ∃ x : Fin s → F, MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hP (MvPolynomial.funext fun x => by rw [h x, map_zero])

end SymPowerTensorDiagonal
end DeRhamReciprocity.F.SymPowerTensorMap
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap
namespace SeparableDiagonalPoint
open SymPowerTensorDiagonal

def dv {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (d l : Fin s → F)
    (u : Fin D) : F := ∏ t, l t ^ (k t - (e u t).val) * (d t / l t) ^ (e u t).val

def mq {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (u : Fin D) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun t => 2 * (k t - (e u t).val)

def qm {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (d : Fin s → F)
    (u : Fin D) : MvPolynomial (Fin s) F :=
  MvPolynomial.monomial (mq k e u) (∏ t, d t ^ (e u t).val)

theorem monomialExponent_ne {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (u v : Fin D) (h : u ≠ v) :
    mq k e u ≠ mq k e v := by
  intro h'
  apply h
  apply e.injective
  funext t
  have := congrArg (fun f : Fin s →₀ ℕ => f t) h'
  simp only [mq, Finsupp.coe_equivFunOnFinite_symm] at this
  have h1 := (e u t).isLt
  have h2 := (e v t).isLt
  exact Fin.ext (by omega)

theorem mq_ne_of_exists_odd {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (hk : ∃ t, ¬ 2 ∣ k t) (u : Fin D) :
    mq k e u ≠ Finsupp.equivFunOnFinite.symm k := by
  intro h'
  obtain ⟨t, ht⟩ := hk
  have := congrArg (fun f : Fin s →₀ ℕ => f t) h'
  simp only [mq, Finsupp.coe_equivFunOnFinite_symm] at this
  omega

theorem eval_clearedPolynomial₂ {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (d l : Fin s → F)
    (hl : ∀ t, l t ≠ 0) (u : Fin D) :
    MvPolynomial.eval l (qm k e d u) = dv k e d l u * ∏ t, l t ^ k t := by
  rw [qm, mq, eval_mono, dv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [term_eq _ _ _ _ (Nat.lt_succ_iff.mp (e u t).isLt) (hl t)]

theorem exists_good {F : Type} [Field F] [Infinite F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (hk : ∃ t, ¬ 2 ∣ k t) (d : Fin s → F) (hd : ∀ t, d t ≠ 0) (T : Finset F) :
    ∃ l : Fin s → F, (∀ t, l t ≠ 0) ∧ Function.Injective (dv k e d l) ∧ ∀ u, ∀ τ ∈ T, dv k e d l u ≠ τ := by
  have hc : ∀ u : Fin D, (∏ t, d t ^ (e u t).val) ≠ 0 := fun u =>
    Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hd t)
  set R : MvPolynomial (Fin s) F := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 with hR
  set P : MvPolynomial (Fin s) F := (∏ t, MvPolynomial.X t) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≠ p.2), (qm k e d p.1 - qm k e d p.2)) *
    ∏ p ∈ (Finset.univ : Finset (Fin D)) ×ˢ T, (qm k e d p.1 - MvPolynomial.C p.2 * R) with hP
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun t _ => MvPolynomial.X_ne_zero t
    · refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      exact mono_sub_ne _ _ _ _ (monomialExponent_ne k e _ _ (Finset.mem_filter.mp hp).2) (hc _)
    · refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
      rw [hR, MvPolynomial.C_mul_monomial]
      exact mono_sub_ne _ _ _ _ (mq_ne_of_exists_odd k e hk _) (hc _)
  obtain ⟨l, hl⟩ := exists_eval_ne_zero₂ P hP0
  simp only [hP, map_mul, map_prod, MvPolynomial.eval_X, map_sub, MvPolynomial.eval_C] at hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.mp hl).imp_left mul_ne_zero_iff.mp
  have hl0 : ∀ t, l t ≠ 0 := fun t => Finset.prod_ne_zero_iff.mp h1 t (Finset.mem_univ t)
  refine ⟨l, hl0, fun u v huv => ?_, fun u τ hτ h => ?_⟩
  · by_contra h
    have := Finset.prod_ne_zero_iff.mp h2 (u, v) (by simp [h])
    rw [eval_clearedPolynomial₂ k e d l hl0, eval_clearedPolynomial₂ k e d l hl0, huv, sub_self] at this
    exact this rfl
  · have := Finset.prod_ne_zero_iff.mp h3 (u, τ) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hτ⟩)
    rw [eval_clearedPolynomial₂ k e d l hl0, h, hR, eval_mono, one_mul, sub_self] at this
    exact this rfl

end SeparableDiagonalPoint
end DeRhamReciprocity.F.SymPowerTensorMap
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap

theorem symSep_holds : SymSep := by
  intro F _ _ _ s D k e hk y hy T
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨l, hl, hinj, hT⟩ := SeparableDiagonalPoint.exists_good k e hk (fun t => (y t).det) hy T
  refine ⟨fun t => (y t)⁻¹ * Matrix.diagonal ![l t, (y t).det / l t], ?_, ?_⟩
  · intro t
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_diagonal, Fin.prod_univ_two, Ring.inverse_eq_inv']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hy t, hl t]
  · have hyz : y * (fun t => (y t)⁻¹ * Matrix.diagonal ![l t, (y t).det / l t]) =
        fun t => Matrix.diagonal ![l t, (y t).det / l t] := by
      funext t
      exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hy t))
    rw [hyz, SymPowerTensorDiagonal.phi_diag, Matrix.charpoly_diagonal]
    refine ⟨Polynomial.separable_prod_X_sub_C_iff.mpr hinj, fun τ hτ h => ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_prod] at h
    obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp h
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
    exact hT u τ hτ hu.symm

end DeRhamReciprocity.F.SymPowerTensorMap

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductAutomorphyPolarization
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def ReIdx : Prop := ∀ (p n n' : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (r : Rep n (Ol p)) (r' : Rep n' (Ol p))
  (σ : Fin n' ≃ Fin n), IsRep (Gal K) r' → (∀ g ∈ Gal K, (r' g).val = (r g).val.submatrix σ σ) →
  (Irr (Gal K) (gen r) ↔ Irr (Gal K) (gen r')) ∧
  ∀ (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (π : Cusp K (Fin n)), Aut K ι e μ r π →
    ∃ π' : Cusp K (Fin n'), Aut K ι e μ r' π' ∧ ∀ P : Ideal Zb, Sph π P → Sph π' P

def EmptyProductEqCharacter : Prop := ∀ (p D : ℕ) [Fact p.Prime] (M : Fld) (θ : G → (Ol p)ˣ) (Y : Fin 0 → Rep 2 (Ol p))
  (k : Fin 0 → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)),
  IsPrd (Gal M) θ Y k eZ Z → (IsRep (Gal M) (c1 θ) → IsRep (Gal M) Z) ∧ ∃ σ : Fin D ≃ Fin 1, (∀ g ∈ Gal M, (Z g).val = (c1 θ g).val.submatrix σ σ) ∧
    ∀ (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin 0 → (Qb →+* Ql p) → ℤ), symPowerProductWeights₂ aθ a b k = fun j => {aθ j}

def ProductSuccSplit : Prop := SymmetricPowerBlockAlgebra → ∀ (p s D : ℕ) [Fact p.Prime] (M : Fld) (θ : G → (Ol p)ˣ) (Y : Fin (s + 1) → Rep 2 (Ol p))
  (k : Fin (s + 1) → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), IsPrd (Gal M) θ Y k eZ Z →
  ((∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) → IsRep (Gal M) Z) ∧ ∃ (D' : ℕ) (eZ' : Fin D' ≃ ∀ t : Fin s, Fin (k t.castSucc + 1)) (Z' : Rep D' (Ol p))
    (S : Rep (k (Fin.last s) + 1) (Ol p)) (σ : Fin D ≃ Fin (D' * (k (Fin.last s) + 1))),
    IsPrd (Gal M) θ (fun t => Y t.castSucc) (fun t => k t.castSucc) eZ' Z' ∧
    IsSym (k (Fin.last s)) (Gal M) (Y (Fin.last s)) S ∧ ((∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) S) ∧
    (∀ g ∈ Gal M, (Z g).val = (tn Z' S g).val.submatrix σ σ) ∧
    ∀ (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin (s + 1) → (Qb →+* Ql p) → ℤ), symPowerProductWeights₂ aθ a b k = fun j =>
      multisetSumset (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j)
        (symPowerWeights (k (Fin.last s)) (a (Fin.last s) j) (b (Fin.last s) j))

def JointDensityOfSubfamily : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (T T' C : Type) (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ)
  (j : T' → T), Function.Injective j → IsJointlyZariskiDense K A χ → IsJointlyZariskiDense K (fun t => A (j t)) χ

def SymProductIrreducibility : Prop := SymmetricPowerBlockAlgebra → ∀ (p s D : ℕ) [Fact p.Prime] (M : Fld) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p))
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), (∀ t, IsRep (Gal M) (Y t)) →
  IsRep (Gal M) (c1 θ) → IsJointlyZariskiDense M Y (fun _ : Unit => θ) →
  (IsPrd (Gal M) θ Y k eZ Z → IsRep (Gal M) Z → Irr (Gal M) (gen Z)) ∧
  ∀ (t : Fin s) (m : ℕ) (S : Rep (m + 1) (Ol p)), IsSym m (Gal M) (Y t) S → IsRep (Gal M) S → Irr (Gal M) (gen S)

def NodupL : Prop := ∀ (A B : Multiset ℤ), B ≠ 0 → (multisetSumset A B).Nodup → A.Nodup

def CxN : Prop := ∀ L M : Fld, GalOver (kp L) M → ∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal M, c * g * c ∈ Gal M

def PolRe : Prop := ∀ (p n n' : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (r : Rep n (Ol p)) (r' : Rep n' (Ol p))
  (σ : Fin n' ≃ Fin n), (∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal K, c * g * c ∈ Gal K) →
  (∀ g ∈ Gal K, (r' g).val = (r g).val.submatrix σ σ) → IsSymmetricallyPolarised K e r → IsSymmetricallyPolarised K e r'

def TensorSymmetricPairing : Prop := ∀ (p n m : ℕ) [Fact p.Prime] (K : Fld) (e e' : ℤ) (r : Rep n (Ol p)) (r' : Rep m (Ol p)),
  IsSymmetricallyPolarised K e r → IsSymmetricallyPolarised K e' r' → IsSymmetricallyPolarised K (e + e') (tn r r')

def PolSym : Prop := SymmetricPowerBlockAlgebra → ∀ (p k : ℕ) [Fact p.Prime] (M : Fld) (w : ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)),
  (∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal M, c * g * c ∈ Gal M) → IsSymmetricallyPolarised M w Y → IsSym k (Gal M) Y S → IsSymmetricallyPolarised M (k * w) S

def PolInd : Prop := ∀ (p D N : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (eB : Fin N ≃ I × Fin D)
  (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (e : ℤ), Fd L → Fd M → GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ →
  IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsSymmetricallyPolarised M e Z → IsSymmetricallyPolarised L e B

structure PolarisedProductHypotheses : Prop where
  symA : SymmetricPowerBlockAlgebra
  zero : EmptyProductEqCharacter
  split : ProductSuccSplit
  cxN : CxN
  polRe : PolRe
  tensorSymmetricPairing₂ : TensorSymmetricPairing
  polSym : PolSym
  polInd : PolInd

structure Hyp : Prop where
  tensorProductProperties₂ : TensorProductProperties
  sym : SymX
  symA : SymmetricPowerBlockAlgebra
  reIdx : ReIdx
  zero : EmptyProductEqCharacter
  split : ProductSuccSplit
  jzSub : JointDensityOfSubfamily
  irrJ : SymProductIrreducibility
  nodupL : NodupL

end ProductAutomorphyPolarization
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductAutomorphyInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

def Q (s : ℕ) : Prop := ∀ (p D : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1))
  (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), Fd M →
  (∀ t, Aut M ι (w t) (fun j => {a t j, b t j}) (Y t) (πY t)) → Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ →
  IsPrd (Gal M) θ Y k eZ Z → (∀ j, (symPowerProductWeights₂ aθ a b k j).Nodup) → IsJointlyZariskiDense M Y (fun _ : Unit => θ) →
  IsRep (Gal M) Z ∧ Irr (Gal M) (gen Z) ∧ ∃ Ψ : Cusp M (Fin D), Aut M ι (wθ + ∑ t, k t * w t) (symPowerProductWeights₂ aθ a b k) Z Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph χ P → (∀ t, Sph (πY t) P) → Sph Ψ P

theorem q_zero (h : Hyp) : Q 0 := by
  intro p D _ ι M _ Y πY w a b θ χ wθ aθ k eZ Z hM hY hθ hP hN hJ
  have hθR : IsRep (Gal M) (c1 θ) := hθ.att.1
  obtain ⟨hZR0, σ, hσ, hW⟩ := h.zero p D M θ Y k eZ Z hP
  have hZR := hZR0 hθR
  have hI := (h.irrJ h.symA p 0 D M θ Y k eZ Z (fun t => t.elim0) hθR hJ).1 hP hZR
  refine ⟨hZR, hI, ?_⟩
  obtain ⟨Ψ, hΨ, hS⟩ := (h.reIdx p 1 D M (c1 θ) Z σ hZR hσ).2 ι wθ (fun j => {aθ j}) χ hθ
  refine ⟨Ψ, ?_, fun P _ hχ _ => hS P hχ⟩
  rw [hW aθ a b]
  simpa using hΨ

theorem symPowerWeights_ne_zero (m : ℕ) (x y : ℤ) : symPowerWeights m x y ≠ 0 := by
  simp [symPowerWeights, Multiset.range_succ]

theorem q_succ (h : Hyp) (s : ℕ) (ih : Q s) : Q (s + 1) := by
  intro p D _ ι M _ Y πY w a b θ χ wθ aθ k eZ Z hM hY hθ hP hN hJ
  have hθR : IsRep (Gal M) (c1 θ) := hθ.att.1
  have hYR : ∀ t, IsRep (Gal M) (Y t) := fun t => (hY t).att.1
  obtain ⟨hZR0, D', eZ', Z', S, σ, hP', hSy, hSR0, hσ, hW⟩ := h.split h.symA p s D M θ Y k eZ Z hP
  have hZR := hZR0 hYR hθR
  have hSR := hSR0 hYR
  have hJ' : IsJointlyZariskiDense M (fun t : Fin s => Y t.castSucc) (fun _ : Unit => θ) :=
    h.jzSub p M (Fin (s + 1)) (Fin s) Unit Y _ Fin.castSucc (Fin.castSucc_injective s) hJ
  have hN2 : ∀ j, (multisetSumset (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j)
      (symPowerWeights (k (Fin.last s)) (a (Fin.last s) j) (b (Fin.last s) j))).Nodup := fun j => by
    have := hN j
    rw [hW aθ a b] at this
    exact this
  have hN' : ∀ j, (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j).Nodup :=
    fun j => h.nodupL _ _ (symPowerWeights_ne_zero _ _ _) (hN2 j)
  obtain ⟨_, _, Ψ', hΨ', hS'⟩ := ih p D' ι M (fun t => Y t.castSucc) (fun t => πY t.castSucc) (fun t => w t.castSucc)
    (fun t => a t.castSucc) (fun t => b t.castSucc) θ χ wθ aθ (fun t => k t.castSucc) eZ' Z' hM (fun t => hY t.castSucc)
    hθ hP' hN' hJ'
  have hIJ := h.irrJ h.symA p (s + 1) D M θ Y k eZ Z hYR hθR hJ
  have hIZ := hIJ.1 hP hZR
  have hIS := hIJ.2 (Fin.last s) _ S hSy hSR
  obtain ⟨ΨS, hΨS, hSS⟩ := h.sym p (k (Fin.last s)) ι M (w (Fin.last s)) (a (Fin.last s)) (b (Fin.last s))
    (Y (Fin.last s)) S (πY (Fin.last s)) hM (hY _) hSy hSR hIS
  have hRe := h.reIdx p (D' * (k (Fin.last s) + 1)) D M (tn Z' S) Z σ hZR hσ
  have hIT : Irr (Gal M) (gen (tn Z' S)) := hRe.1.2 hIZ
  have hD' : 0 < D' := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact (eZ'.symm fun _ => 0).elim0
  obtain ⟨ΨT, hΨT, hST⟩ := h.tensorProductProperties₂ p D' (k (Fin.last s) + 1) ι M _ _ _ _ Z' S Ψ' ΨS hD' (Nat.succ_pos _) hM hΨ' hΨS
    hN2 hIT
  obtain ⟨Ψ, hΨ, hSΨ⟩ := hRe.2 ι _ _ ΨT hΨT
  refine ⟨hZR, hIZ, Ψ, ?_, fun P hPm hχ hπ => hSΨ P (hST P hPm (hS' P hPm hχ fun t => hπ _) (hSS P hPm (hπ _)))⟩
  have he : wθ + ∑ t, (k t : ℤ) * w t = (wθ + ∑ t : Fin s, (k t.castSucc : ℤ) * w t.castSucc) +
      (k (Fin.last s) : ℤ) * w (Fin.last s) := by
    rw [Fin.sum_univ_castSucc]
    ring
  rw [he, hW aθ a b]
  exact hΨ

theorem q_all (h : Hyp) : ∀ s, Q s
  | 0 => q_zero h
  | s + 1 => q_succ h s (q_all h s)

theorem blockProductAutomorphy_of (h : Hyp) : BlockProductAutomorphy := fun p s D _ ι M _ Y πY w a b θ χ wθ aθ k eZ Z =>
  q_all h s p D ι M Y πY w a b θ χ wθ aθ k eZ Z

end ProductAutomorphyInduction
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace JointDensitySubfamily
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

theorem nodupL : NodupL := by
  intro A B hB h
  unfold multisetSumset at h
  rw [Multiset.nodup_bind] at h
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hB
  obtain ⟨l, rfl, hl⟩ := h.2
  rw [Multiset.coe_nodup]
  refine hl.imp fun {x y} hxy hEq => ?_
  subst hEq
  exact Multiset.disjoint_left.1 hxy (Multiset.mem_map_of_mem _ hb) (Multiset.mem_map_of_mem _ hb)

theorem jointDensityOfSubfamily_holds : JointDensityOfSubfamily := by
  intro p _ K T T' C A χ j hj hJ N hN f hf g hg s hs
  have key : ∀ (g : G) (s0 : T → Matrix (Fin 2) (Fin 2) (Ql p)) (s : T' → Matrix (Fin 2) (Fin 2) (Ql p)),
      (∀ t', s0 (j t') = s t') → MvPolynomial.eval (cz (fun t => A (j t)) χ g s) f =
        MvPolynomial.eval (cz A χ g s0) (MvPolynomial.rename (Sum.map (Prod.map j id) id) f) := by
    intro g s0 s h
    rw [MvPolynomial.eval_rename]
    have e1 : cz (fun t => A (j t)) χ g s = cz A χ g s0 ∘ Sum.map (Prod.map j id) id := by
      funext q
      rcases q with ⟨t, u, v⟩ | c <;> simp [cz, h]
    rw [e1]
  have hdet : ∀ t, (Function.extend j s 1 t).det = 1 := by
    intro t
    unfold Function.extend
    split_ifs with h
    · exact hs _
    · simp
  have := hJ N hN (MvPolynomial.rename (Sum.map (Prod.map j id) id) f)
    (fun g hg => by rw [← key g 1 1 fun _ => rfl]; exact hf g hg) g hg (Function.extend j s 1) hdet
  rw [← key g _ s fun t' => hj.extend_apply s 1 t'] at this
  exact this

end JointDensitySubfamily
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductPolarizationInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

def PolarisationFirstClause (s : ℕ) : Prop := ∀ (p D : ℕ) [Fact p.Prime] (M : Fld) (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ)
  (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)),
  (∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal M, c * g * c ∈ Gal M) →
  (∀ t, IsSymmetricallyPolarised M (w t) (Y t)) → IsSymmetricallyPolarised M wθ (c1 θ) → IsPrd (Gal M) θ Y k eZ Z → IsSymmetricallyPolarised M (wθ + ∑ t, k t * w t) Z

theorem polarisationFirstClause_zero (h : PolarisedProductHypotheses) : PolarisationFirstClause 0 := by
  intro p D _ M Y w θ wθ k eZ Z hc hY hθ hP
  obtain ⟨-, σ, hσ, -⟩ := h.zero p D M θ Y k eZ Z hP
  have := h.polRe p 1 D M wθ (c1 θ) Z σ hc hσ hθ
  simpa using this

theorem polarisationFirstClause_succ (h : PolarisedProductHypotheses) (s : ℕ) (ih : PolarisationFirstClause s) : PolarisationFirstClause (s + 1) := by
  intro p D _ M Y w θ wθ k eZ Z hc hY hθ hP
  obtain ⟨-, D', eZ', Z', S, σ, hP', hSy, -, hσ, -⟩ := h.split h.symA p s D M θ Y k eZ Z hP
  have h1 := ih p D' M (fun t => Y t.castSucc) (fun t => w t.castSucc) θ wθ (fun t => k t.castSucc) eZ' Z' hc
    (fun t => hY _) hθ hP'
  have h2 := h.polSym h.symA p (k (Fin.last s)) M (w (Fin.last s)) (Y (Fin.last s)) S hc (hY _) hSy
  have h3 := h.tensorSymmetricPairing₂ p D' (k (Fin.last s) + 1) M _ _ Z' S h1 h2
  have h4 := h.polRe p _ D M _ (tn Z' S) Z σ hc hσ h3
  have he : wθ + ∑ t, (k t : ℤ) * w t = (wθ + ∑ t : Fin s, (k t.castSucc : ℤ) * w t.castSucc) +
      (k (Fin.last s) : ℤ) * w (Fin.last s) := by
    rw [Fin.sum_univ_castSucc]
    ring
  rw [he]
  exact h4

theorem polarisationFirstClause_all (h : PolarisedProductHypotheses) : ∀ s, PolarisationFirstClause s
  | 0 => polarisationFirstClause_zero h
  | s + 1 => polarisationFirstClause_succ h s (polarisationFirstClause_all h s)

theorem polarisedProduct_of_hypotheses (h : PolarisedProductHypotheses) : SymmetricPairingBlocksInduction := by
  intro p s D N _ L M I _ σ Y w θ wθ k eZ eB Z B e hL hM hLM hkM hR
  exact ⟨fun hY hθ hP => polarisationFirstClause_all h s p D M Y w θ wθ k eZ Z (h.cxN L M hkM) hY hθ hP,
    fun hI hB hZ => h.polInd p D N L M I σ eB Z B e hL hM hLM hkM hR hI hB hZ⟩

end ProductPolarizationInduction
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace RepresentationReindex
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

theorem irr_re {F : Type} [Field F] {n : ℕ} (H : Subgroup G) (A B : G → Matrix (Fin n) (Fin n) F) (σ : Fin n ≃ Fin n)
    (hAB : ∀ g ∈ H, B g = (A g).submatrix σ σ)
    (hA : ∀ V : Submodule F (Fin n → F), (∀ h ∈ H, ∀ v ∈ V, A h *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∀ V : Submodule F (Fin n → F), (∀ h ∈ H, ∀ v ∈ V, B h *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤ := by
  intro V hV
  have hm : ∀ (M : Matrix (Fin n) (Fin n) F) (w : Fin n → F), M.submatrix σ σ *ᵥ (w ∘ σ) = (M *ᵥ w) ∘ σ := by
    intro M w
    funext i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ (fun x => M (σ i) x * w x)
  let W : Submodule F (Fin n → F) := V.comap (LinearMap.funLeft F F σ)
  have hW : ∀ w, w ∈ W ↔ w ∘ σ ∈ V := fun w => Iff.rfl
  have hst : ∀ h ∈ H, ∀ w ∈ W, A h *ᵥ w ∈ W := by
    intro h hh w hw
    rw [hW] at hw ⊢
    rw [← hm, ← hAB h hh]
    exact hV h hh _ hw
  rcases hA W hst with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have h2 : v ∘ σ.symm ∈ W := by
      rw [hW]
      convert hv using 1
      funext i
      simp
    rw [h0, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot]
    funext i
    have := congrFun h2 (σ i)
    simpa using this
  · right
    rw [eq_top_iff]
    intro v _
    have h2 : v ∘ σ.symm ∈ W := by rw [h1]; exact Submodule.mem_top
    rw [hW] at h2
    convert h2 using 1
    funext i
    simp

theorem gen_re {p n : ℕ} [Fact p.Prime] (r r' : Rep n (Ol p)) (σ : Fin n ≃ Fin n) (g : G)
    (h : (r' g).val = (r g).val.submatrix σ σ) : (gen r' g).val = (gen r g).val.submatrix σ σ := by
  have e : ∀ x : GL (Fin n) (Ol p), (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) x).val =
      x.val.map (algebraMap (Ol p) (Ql p)) := fun x => rfl
  simp only [gen, e, h]
  rfl

theorem reIdx : ReIdx := by
  intro p n n' _ K _ r r' σ hR' hrel
  have hn : n' = n := by simpa using Fintype.card_congr σ
  subst hn
  have hg : ∀ g ∈ Gal K, (gen r' g).val = (gen r g).val.submatrix σ σ := fun g hg => gen_re r r' σ g (hrel g hg)
  have hg' : ∀ g ∈ Gal K, (gen r g).val = (gen r' g).val.submatrix σ.symm σ.symm := by
    intro g hgK
    rw [hg g hgK]
    ext i j
    simp
  refine ⟨⟨fun hI => irr_re (Gal K) (fun g => (gen r g).val) (fun g => (gen r' g).val) σ hg hI,
    fun hI => irr_re (Gal K) (fun g => (gen r' g).val) (fun g => (gen r g).val) σ.symm hg' hI⟩, ?_⟩
  intro ι e μ π hA
  obtain ⟨-, B, hB⟩ := hA.att
  refine ⟨π, ⟨hA.conjSelfDual₂, ⟨hR', B, fun P hP hOff => ?_⟩, hA.reg, hA.inf⟩, fun P h => h⟩
  obtain ⟨hS, hU, hF⟩ := hB P hP hOff
  refine ⟨hS, fun g hgI => ?_, fun φ hφ => ?_⟩
  · apply Units.ext
    rw [hrel g hgI.2, hU g hgI]
    simp
  · have hφK : φ⁻¹ ∈ Gal K := inv_mem hφ.1
    rw [hg _ hφK, ← hF φ hφ]
    congr 1
    have : (gen r φ⁻¹).val.submatrix σ σ = Matrix.reindex σ.symm σ.symm (gen r φ⁻¹).val := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [this, Matrix.charpoly_reindex]

end RepresentationReindex
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace PolarizationReindex
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

theorem complexConjugation_mul_self (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  apply AlgEquiv.ext
  intro z
  apply φ.injective
  simp [AlgEquiv.mul_apply, hφ]

theorem cxN : CxN := by
  intro L M hkM c hc g hg
  have hcK : c ∈ Gal (kp L) := by
    show c ∈ (kp L).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure hc)
  have := hkM.2 c hcK g hg
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (complexConjugation_mul_self c hc)
  rwa [hci] at this

theorem polRe : PolRe := by
  intro p n n' _ K e r r' σ hc hrel hP
  have hn : n' = n := by simpa using Fintype.card_congr σ
  subst hn
  intro c hcx
  obtain ⟨J, hJs, hJd, hJ⟩ := hP c hcx
  refine ⟨J.submatrix σ σ, hJs.submatrix σ, by rwa [Matrix.det_submatrix_equiv_self], fun g hg => ?_⟩
  have := hJ g hg
  rw [RepresentationReindex.gen_re r r' σ g (hrel g hg), RepresentationReindex.gen_re r r' σ _ (hrel _ (hc c hcx g hg)),
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  conv_rhs => rw [← this]
  rfl

end PolarizationReindex
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace PolarizationTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open ProductAutomorphyPolarization

theorem eps_ne {p : ℕ} [Fact p.Prime] (g : G) : eps p g ≠ 0 := by
  unfold eps
  exact (_root_.map_ne_zero _).2 (by simp)

theorem generic_tensor_val_eq_submatrix_kronecker {p n m : ℕ} [Fact p.Prime] (r : Rep n (Ol p)) (r' : Rep m (Ol p)) (g : G) :
    (gen (tn r r') g).val = ((gen r g).val ⊗ₖ (gen r' g).val).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  simp [gen, tn, Matrix.kroneckerMap_apply, Matrix.reindex_apply]
  rfl

theorem ex_e (k : ℕ) (x : ℤ) : (k : ℤ) - 1 - ((k : ℤ) - 1 - x) = x := by ring

theorem tensorSymmetricPairing₂ : TensorSymmetricPairing := by
  intro p n m _ K e e' r r' hP hP' c hc
  obtain ⟨J, hJs, hJd, hJ⟩ := hP c hc
  obtain ⟨J', hJs', hJd', hJ'⟩ := hP' c hc
  refine ⟨(J ⊗ₖ J').submatrix finProdFinEquiv.symm finProdFinEquiv.symm, ?_, ?_, fun g hg => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_submatrix, ← Matrix.kroneckerMap_transpose, hJs.eq, hJs'.eq]
  · rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hJd) (pow_ne_zero _ hJd')
  · have h1 := hJ g hg
    have h2 := hJ' g hg
    rw [ex_e] at h1 h2 ⊢
    rw [generic_tensor_val_eq_submatrix_kronecker, generic_tensor_val_eq_submatrix_kronecker, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    conv_rhs => rw [← h1, ← h2]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← zpow_add₀ (eps_ne g)]
    rfl

end PolarizationTensor
end DeRhamReciprocity.F
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductAutomorphy
open ProductAutomorphyPolarization

theorem blockProductAutomorphy_of (hT : TensorProductProperties) (hS : SymX) (hA : SymmetricPowerBlockAlgebra) (hZ : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hI : SymProductIrreducibility) : BlockProductAutomorphy :=
  ProductAutomorphyInduction.blockProductAutomorphy_of ⟨hT, hS, hA, RepresentationReindex.reIdx, hZ, hSp, JointDensitySubfamily.jointDensityOfSubfamily_holds, hI, JointDensitySubfamily.nodupL⟩

theorem polarisedProduct_of_sym_of_induced (hA : SymmetricPowerBlockAlgebra) (hZ : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hPS : PolSym) (hPI : PolInd) : SymmetricPairingBlocksInduction :=
  ProductPolarizationInduction.polarisedProduct_of_hypotheses ⟨hA, hZ, hSp, PolarizationReindex.cxN, PolarizationReindex.polRe, PolarizationTensor.tensorSymmetricPairing₂, hPS, hPI⟩

end ProductAutomorphy
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductRepresentation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

def IsCoeffwiseContinuous₃ {α R : Type} [CommRing R] [TopologicalSpace α] [TopologicalSpace R] (f : α → R[X]) : Prop :=
  ∀ n, Continuous fun a => (f a).coeff n

section cc
variable {α R : Type} [CommRing R] [TopologicalSpace α] [TopologicalSpace R]

theorem cc_add [IsTopologicalRing R] {f g : α → R[X]} (hf : IsCoeffwiseContinuous₃ f) (hg : IsCoeffwiseContinuous₃ g) : IsCoeffwiseContinuous₃ fun a => f a + g a := fun n => by
  simp only [coeff_add]; exact (hf n).add (hg n)

theorem cc_mul [IsTopologicalRing R] {f g : α → R[X]} (hf : IsCoeffwiseContinuous₃ f) (hg : IsCoeffwiseContinuous₃ g) : IsCoeffwiseContinuous₃ fun a => f a * g a := fun n => by
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun x _ => (hf x.1).mul (hg x.2)

theorem cc_pow [IsTopologicalRing R] {f : α → R[X]} (hf : IsCoeffwiseContinuous₃ f) (m : ℕ) : IsCoeffwiseContinuous₃ fun a => f a ^ m := by
  induction m with
  | zero => intro n; simp only [pow_zero]; exact continuous_const
  | succ m ih => simp only [pow_succ]; exact cc_mul ih hf

theorem cc_C {c : α → R} (hc : Continuous c) : IsCoeffwiseContinuous₃ fun a => C (c a) := fun n => by
  by_cases hn : n = 0
  · simpa [coeff_C, hn] using hc
  · simp only [coeff_C, hn, if_false]; exact continuous_const

theorem cc_X : IsCoeffwiseContinuous₃ fun _ : α => (X : R[X]) := fun _ => continuous_const
end cc

theorem sym_cont (k : ℕ) (i j : Fin (k + 1)) :
    Continuous fun x : Matrix (Fin 2) (Fin 2) (Ql p) => symMat k x i j := by
  have hl : ∀ a b c d : Fin 2, IsCoeffwiseContinuous₃ fun x : Matrix (Fin 2) (Fin 2) (Ql p) => C (x a b) + C (x c d) * X :=
    fun a b c d => cc_add (cc_C (continuous_apply_apply a b)) (cc_mul (cc_C (continuous_apply_apply c d)) cc_X)
  exact cc_mul (cc_pow (hl 0 0 1 0) (k - j.val)) (cc_pow (hl 0 1 1 1) j.val) i.val

theorem c1_val (θ : G → (Ol p)ˣ) (g : G) : (c1 θ g).val = Matrix.diagonal fun _ => (θ g : Ol p) := rfl

theorem gen_val {m : ℕ} (r : Rep m (Ol p)) (g : G) : (gen r g).val = (r g).val.map (algebraMap (Ol p) (Ql p)) := rfl

theorem map_inj {m : ℕ} : Function.Injective fun x : Matrix (Fin m) (Fin m) (Ol p) => x.map (algebraMap (Ol p) (Ql p)) :=
  fun x y h => Matrix.ext fun u v => Subtype.ext (congrFun (congrFun h u) v)

section phi
variable {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

def symProductMatrixRing {A : Type} [CommRing A] (y : Fin s → Matrix (Fin 2) (Fin 2) A) : Matrix (Fin D) (Fin D) A :=
  fun u v => ∏ t, symMat (k t) (y t) (e u t) (e v t)

theorem sym_map (hA : SymmetricPowerBlockAlgebra) (m : ℕ) (x : Matrix (Fin 2) (Fin 2) (Ol p)) :
    (symMat m x).map (algebraMap (Ol p) (Ql p)) = symMat m (x.map (algebraMap (Ol p) (Ql p))) :=
  (hA (Ql p) 0 1 Fin.elim0 (Equiv.ofUnique _ _)).2.2.2.2.2 (Ol p) _ m x

theorem symProductMatrixRing_map (hA : SymmetricPowerBlockAlgebra) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ol p)) :
    (symProductMatrixRing k e y).map (algebraMap (Ol p) (Ql p)) = symProductMatrixRing k e fun t => (y t).map (algebraMap (Ol p) (Ql p)) := by
  ext u v
  simp only [Matrix.map_apply, symProductMatrixRing, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← sym_map hA]
  rfl

theorem symProductMatrixRing_mul (hA : SymmetricPowerBlockAlgebra) (y z : Fin s → Matrix (Fin 2) (Fin 2) (Ol p)) :
    symProductMatrixRing k e (y * z) = symProductMatrixRing k e y * symProductMatrixRing k e z := by
  apply map_inj
  have h1 : ∀ y z : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), symProductMatrixRing k e (y * z) = symProductMatrixRing k e y * symProductMatrixRing k e z :=
    (hA (Ql p) s D k e).1
  simp only [Matrix.map_mul, symProductMatrixRing_map k e hA]
  rw [← h1]
  have : (fun t => ((y * z) t).map (algebraMap (Ol p) (Ql p))) =
      (fun t => (y t).map (algebraMap (Ol p) (Ql p))) * fun t => (z t).map (algebraMap (Ol p) (Ql p)) := by
    funext t; simp [Matrix.map_mul]
  rw [this]

theorem symProductMatrixRing_one (hA : SymmetricPowerBlockAlgebra) : symProductMatrixRing k e (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ol p)) = 1 := by
  apply map_inj
  have h1 : symProductMatrixRing k e (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := (hA (Ql p) s D k e).2.1
  simp only [symProductMatrixRing_map k e hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have : (fun t => (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ol p)) t |>.map (algebraMap (Ol p) (Ql p))) = 1 := by
    funext t; simp only [Pi.one_apply]; exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [this, h1]

def twistedSymProductMatrix (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (g : G) : Matrix (Fin D) (Fin D) (Ol p) :=
  (θ g : Ol p) • symProductMatrixRing k e fun t => (Y t g).val

theorem isUnit_twistedSymProductMatrix (hA : SymmetricPowerBlockAlgebra) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (g : G) : IsUnit (twistedSymProductMatrix k e θ Y g) := by
  have h : twistedSymProductMatrix k e θ Y g * (((θ g)⁻¹ : (Ol p)ˣ) : Ol p) • symProductMatrixRing k e (fun t => ((Y t g)⁻¹ : GL (Fin 2) (Ol p)).val) = 1 := by
    rw [twistedSymProductMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← symProductMatrixRing_mul k e hA]
    have : ((fun t => (Y t g).val) * fun t => ((Y t g)⁻¹ : GL (Fin 2) (Ol p)).val) = 1 := by
      funext t; simp
    rw [this, symProductMatrixRing_one k e hA]
    simp
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h)

def productRep (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) : Rep D (Ol p) := fun g =>
  if h : IsUnit (twistedSymProductMatrix k e θ Y g) then h.unit else 1

theorem productRep_val (hA : SymmetricPowerBlockAlgebra) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (g : G) :
    (productRep k e θ Y g).val = twistedSymProductMatrix k e θ Y g := by
  rw [productRep, dif_pos (isUnit_twistedSymProductMatrix k e hA θ Y g)]
  rfl

theorem isPrd_productRep (hA : SymmetricPowerBlockAlgebra) (H : Subgroup G) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) :
    IsPrd H θ Y k e (productRep k e θ Y) := fun g _ u v => by
  rw [productRep_val k e hA]
  rfl

theorem val_eq_phiU_of_isPrd {H : Subgroup G} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {Z : Rep D (Ol p)}
    (hZ : IsPrd H θ Y k e Z) {g : G} (hg : g ∈ H) : (Z g).val = twistedSymProductMatrix k e θ Y g := by
  ext u v
  rw [hZ g hg u v]
  rfl
end phi

theorem th_mul {H : Subgroup G} {θ : G → (Ol p)ˣ} (hθ : IsRep H (c1 θ)) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    θ (a * b) = θ a * θ b := by
  have := congrArg (fun x : GL (Fin 1) (Ol p) => x.val 0 0) (hθ.1 a ha b hb)
  simp only [Units.val_mul, c1_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact Units.ext (by simpa using this)

theorem isRep_of_isPrd {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (hA : SymmetricPowerBlockAlgebra) {H : Subgroup G}
    {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {Z : Rep D (Ol p)}
    (hY : ∀ t, IsRep H (Y t)) (hθ : IsRep H (c1 θ)) (hZ : IsPrd H θ Y k e Z) : IsRep H Z := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, val_eq_phiU_of_isPrd k e hZ (H.mul_mem ha hb), val_eq_phiU_of_isPrd k e hZ ha, val_eq_phiU_of_isPrd k e hZ hb, twistedSymProductMatrix, twistedSymProductMatrix, twistedSymProductMatrix,
      th_mul hθ ha hb]
    have : (fun t => (Y t (a * b)).val) = (fun t => (Y t a).val) * fun t => (Y t b).val := by
      funext t; rw [(hY t).1 a ha b hb]; rfl
    rw [this, symProductMatrixRing_mul k e hA, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · refine continuousOn_pi.2 fun u => continuousOn_pi.2 fun v => ?_
    have hc : ContinuousOn (fun g => (gen (c1 θ) g).val 0 0 * ∏ t, symMat (k t) (gen (Y t) g).val (e u t) (e v t)) H :=
      ((continuous_apply_apply 0 0).comp_continuousOn hθ.2).mul
        (continuousOn_finsetProd _ fun t _ => (sym_cont (k t) (e u t) (e v t)).comp_continuousOn (hY t).2)
    refine hc.congr fun g hg => ?_
    simp only [gen_val, Matrix.map_apply, c1_val, Matrix.diagonal_apply_eq, hZ g hg u v, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← sym_map hA]
    rfl

end ProductRepresentation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductWeightSplitting
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]
open ProductRepresentation

theorem tensor_val_apply {m n : ℕ} (A : Rep m (Ol p)) (B : Rep n (Ol p)) (g : G) (x x' : Fin (m * n)) :
    (tn A B g).val x x' = (A g).val (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x').1 *
      (B g).val (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x').2 := by
  simp [tn]
  rfl

theorem range_fin (n : ℕ) : Multiset.range n = (Finset.univ : Finset (Fin n)).val.map Fin.val := by
  have h := congrArg Finset.val (Fin.map_valEmbedding_univ (n := n))
  rw [Finset.map_val, Nat.Iio_eq_range, Finset.range_val] at h
  exact h.symm

def symPowerRep (m : ℕ) (Y : Rep 2 (Ol p)) : Rep (m + 1) (Ol p) :=
  productRep (fun _ : Fin 1 => m) (Equiv.funUnique (Fin 1) (Fin (m + 1))).symm (fun _ => 1) fun _ => Y

theorem symPowerRep_val (hA : SymmetricPowerBlockAlgebra) (m : ℕ) (Y : Rep 2 (Ol p)) (g : G) : (symPowerRep m Y g).val = symMat m (Y g).val := by
  ext u v
  have := isPrd_productRep (fun _ : Fin 1 => m) (Equiv.funUnique (Fin 1) (Fin (m + 1))).symm hA ⊤ (fun _ => 1)
    (fun _ => Y) g trivial u v
  rw [symPowerRep, this]
  simp

theorem isRep_one (H : Subgroup G) : IsRep H (c1 fun _ => (1 : (Ol p)ˣ)) := by
  refine ⟨fun a _ b _ => ?_, ?_⟩
  · ext i j
    simp [c1_val, Matrix.diagonal_mul_diagonal]
  · exact ContinuousOn.congr (continuousOn_const (c := (gen (c1 fun _ => (1 : (Ol p)ˣ)) 1).val)) fun g _ => rfl

theorem isRep_symPowerRep (hA : SymmetricPowerBlockAlgebra) {H : Subgroup G} {m : ℕ} {Y : Rep 2 (Ol p)} (hY : IsRep H Y) : IsRep H (symPowerRep m Y) :=
  isRep_of_isPrd (fun _ : Fin 1 => m) (Equiv.funUnique (Fin 1) (Fin (m + 1))).symm hA (fun _ => hY) (isRep_one H)
    (isPrd_productRep _ _ hA H _ _)

section split
variable {s D : ℕ} (k : Fin (s + 1) → ℕ)

abbrev PI : Type := ∀ t : Fin s, Fin (k t.castSucc + 1)

def eI : Fin (Fintype.card (PI k)) ≃ PI k := (Fintype.equivFin _).symm

def sig (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) : Fin D ≃ Fin (Fintype.card (PI k) * (k (Fin.last s) + 1)) :=
  eZ.trans ((Fin.snocEquiv fun t => Fin (k t + 1)).symm.trans ((Equiv.prodComm _ _).trans
    (((eI k).symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))

theorem sig_symm (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (u : Fin D) :
    finProdFinEquiv.symm (sig k eZ u) = ((eI k).symm (Fin.init (eZ u)), eZ u (Fin.last s)) := by
  simp [sig]

theorem split_val (hA : SymmetricPowerBlockAlgebra) {H : Subgroup G} (θ : G → (Ol p)ˣ) (Y : Fin (s + 1) → Rep 2 (Ol p))
    (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) {Z : Rep D (Ol p)} (hZ : IsPrd H θ Y k eZ Z) {g : G} (hg : g ∈ H) :
    (Z g).val = (tn (productRep (fun t => k t.castSucc) (eI k) θ fun t => Y t.castSucc)
      (symPowerRep (k (Fin.last s)) (Y (Fin.last s))) g).val.submatrix (sig k eZ) (sig k eZ) := by
  ext u v
  rw [Matrix.submatrix_apply, tensor_val_apply, sig_symm, sig_symm, symPowerRep_val hA,
    isPrd_productRep (fun t => k t.castSucc) (eI k) hA ⊤ θ (fun t => Y t.castSucc) g trivial, hZ g hg u v,
    Fin.prod_univ_castSucc]
  simp [Fin.init, mul_assoc]

theorem univ_split : (Finset.univ : Finset (∀ t : Fin (s + 1), Fin (k t + 1))).val =
    (Finset.univ : Finset (PI k)).val.bind fun x => (Finset.univ : Finset (Fin (k (Fin.last s) + 1))).val.map
      fun i => Fin.snoc (α := fun t => Fin (k t + 1)) x i := by
  rw [← Finset.map_univ_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun t => Fin (k t + 1))), Finset.map_val,
    ← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
  rfl

theorem symPowerProductWeights₂_split (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin (s + 1) → (Qb →+* Ql p) → ℤ) : symPowerProductWeights₂ aθ a b k = fun j =>
    multisetSumset (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j)
      (symPowerWeights (k (Fin.last s)) (a (Fin.last s) j) (b (Fin.last s) j)) := by
  funext j
  simp only [symPowerProductWeights₂, multisetSumset, symPowerWeights]
  rw [univ_split, Multiset.map_bind, Multiset.bind_map, range_fin, Multiset.map_map]
  congr 1
  funext x
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_castSucc, add_assoc]
end split

end ProductWeightSplitting
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace SubmatrixRepresentation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]
open ProductRepresentation ProductWeightSplitting

theorem isRep_sub {m n : ℕ} {H : Subgroup G} {R : Rep n (Ol p)} {Z : Rep m (Ol p)} (σ : Fin m ≃ Fin n)
    (hR : IsRep H R) (h : ∀ g ∈ H, (Z g).val = (R g).val.submatrix σ σ) : IsRep H Z := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, h _ (H.mul_mem ha hb), h a ha, h b hb, hR.1 a ha b hb, Units.val_mul,
      Matrix.submatrix_mul_equiv]
  · refine continuousOn_pi.2 fun u => continuousOn_pi.2 fun v => ?_
    refine ((continuous_apply_apply (σ u) (σ v)).comp_continuousOn hR.2).congr fun g hg => ?_
    simp only [gen_val, Matrix.map_apply, h g hg, Matrix.submatrix_apply, Function.comp]
end SubmatrixRepresentation

namespace ProductAutomorphyPolarization
open ProductRepresentation ProductWeightSplitting SubmatrixRepresentation

theorem emptyProductEqCharacter_holds : EmptyProductEqCharacter := by
  intro p D _ M θ Y k eZ Z hZ
  have hv : ∀ g ∈ Gal M, (Z g).val = (PolarisedDeformation.c1 θ g).val.submatrix (eZ.trans (Equiv.ofUnique _ (Fin 1)))
      (eZ.trans (Equiv.ofUnique _ (Fin 1))) := by
    intro g hg
    ext u v
    rw [hZ g hg u v, Matrix.submatrix_apply, c1_val,
      Subsingleton.elim ((eZ.trans (Equiv.ofUnique _ (Fin 1))) u) ((eZ.trans (Equiv.ofUnique _ (Fin 1))) v),
      Matrix.diagonal_apply_eq]
    simp
  refine ⟨fun hθ => isRep_sub _ hθ hv, _, hv, fun aθ a b => ?_⟩
  funext j
  simp [symPowerProductWeights₂, Finset.univ_unique]

theorem productSuccSplit_holds : ProductSuccSplit := by
  intro hA p s D _ M θ Y k eZ Z hZ
  exact ⟨fun hY hθ => isRep_of_isPrd k eZ hA hY hθ hZ, Fintype.card (PI k), eI k,
    productRep (fun t => k t.castSucc) (eI k) θ (fun t => Y t.castSucc), symPowerRep (k (Fin.last s)) (Y (Fin.last s)), sig k eZ,
    isPrd_productRep _ _ hA _ _ _, fun g _ => symPowerRep_val hA _ _ g, fun hY => isRep_symPowerRep hA (hY _), fun g hg => split_val k hA θ Y eZ hZ hg,
    fun aθ a b => symPowerProductWeights₂_split k aθ a b⟩

end ProductAutomorphyPolarization
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace SymPowerTensorScalars

def symPowerProductMatrix {F : Type} [CommRing F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) : Matrix (Fin D) (Fin D) F :=
  fun u v => ∏ t, symMat (k t) (y t) (e u t) (e v t)

theorem symMat_scal {F : Type} [CommRing F] (k : ℕ) (c : F) :
    symMat k (c • (1 : Matrix (Fin 2) (Fin 2) F)) = c ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) := by
  ext i j
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  simp only [symMat, Matrix.smul_apply, Matrix.one_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one,
    mul_zero, map_zero, zero_mul, add_zero, zero_add, mul_pow, ← C_pow]
  simp only [coeff_C_mul, coeff_mul_C, coeff_X_pow]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one, one_mul]
    rw [← pow_add, Nat.sub_add_cancel hj]
  · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [h, this]

theorem symPowerProductMatrix_scalar {F : Type} [CommRing F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (c : Fin s → F) : symPowerProductMatrix k e (fun t => c t • (1 : Matrix (Fin 2) (Fin 2) F)) = (∏ t, c t ^ k t) • 1 := by
  ext u v
  simp only [symPowerProductMatrix, symMat_scal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : u = v
  · subst h; simp
  · have h2 : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp h2
    rw [if_neg h, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

end SymPowerTensorScalars
end DeRhamReciprocity.F
end
end
