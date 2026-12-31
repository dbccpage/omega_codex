import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.TupleKroneckerPowers
noncomputable section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def tupleKroneckerPower (d : ℕ) (x : Matrix ι ι R) : Matrix (Fin d → ι) (Fin d → ι) R :=
  Matrix.of fun i j => ∏ k, x (i k) (j k)

theorem tupleKroneckerPower_apply (d : ℕ) (x : Matrix ι ι R) (i j) : tupleKroneckerPower d x i j = ∏ k, x (i k) (j k) := rfl

theorem kroneckerPow_mul (d : ℕ) (x y : Matrix ι ι R) : tupleKroneckerPower d (x * y) = tupleKroneckerPower d x * tupleKroneckerPower d y := by
  ext i j
  simp only [tupleKroneckerPower_apply, mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]

theorem kroneckerPow_one (d : ℕ) : tupleKroneckerPower d (1 : Matrix ι ι R) = 1 := by
  ext i j
  simp only [tupleKroneckerPower_apply, one_apply, Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    exact fun a => h (funext fun k => a k (Finset.mem_univ _))

theorem kroneckerPow_pow (d k : ℕ) (x : Matrix ι ι R) : tupleKroneckerPower d (x ^ k) = tupleKroneckerPower d x ^ k := by
  induction k with
  | zero => simp [kroneckerPow_one]
  | succ k ih => rw [pow_succ, kroneckerPow_mul, ih, pow_succ]

theorem kroneckerPow_map {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (x : Matrix ι ι R) :
    (tupleKroneckerPower d x).map f = tupleKroneckerPower d (x.map f) := by
  ext i j; simp [tupleKroneckerPower_apply, map_prod]

theorem kroneckerPow_diagonal (d : ℕ) (v : ι → R) : tupleKroneckerPower d (diagonal v) = diagonal fun i => ∏ k, v (i k) := by
  ext i j
  simp only [tupleKroneckerPower_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra c; push Not at c; exact h (funext c)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem kroneckerPow_transpose (d : ℕ) (x : Matrix ι ι R) : tupleKroneckerPower d xᵀ = (tupleKroneckerPower d x)ᵀ := by
  ext i j; simp [tupleKroneckerPower_apply]

def Lin (d : ℕ) (f : Matrix ι ι R → R) : Prop :=
  ∃ c : (Fin d → ι) → (Fin d → ι) → R, ∀ x, f x = ∑ i, ∑ j, c i j * tupleKroneckerPower d x i j

theorem lin_zero (d : ℕ) : Lin d (fun _ : Matrix ι ι R => 0) := ⟨fun _ _ => 0, fun _ => by simp⟩

theorem lin_add {d : ℕ} {f g : Matrix ι ι R → R} (hf : Lin d f) (hg : Lin d g) : Lin d (fun x => f x + g x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  refine ⟨fun i j => c i j + c' i j, fun x => ?_⟩
  simp only [hc, hc', add_mul, Finset.sum_add_distrib]

theorem lin_smul {d : ℕ} {f : Matrix ι ι R → R} (a : R) (hf : Lin d f) : Lin d (fun x => a * f x) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i j => a * c i j, fun x => ?_⟩
  simp only [hc, Finset.mul_sum, mul_assoc]

theorem lin_sum {α : Type} (s : Finset α) {d : ℕ} {f : α → Matrix ι ι R → R} (h : ∀ a ∈ s, Lin d (f a)) :
    Lin d (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lin_zero d
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact lin_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem lin_cast {d d' : ℕ} {f : Matrix ι ι R → R} (h : Lin d f) (e : d = d') : Lin d' f := e ▸ h

theorem lin_congr {d : ℕ} {f g : Matrix ι ι R → R} (h : Lin d f) (e : ∀ x, f x = g x) : Lin d g :=
  (funext e : f = g) ▸ h

theorem lin_const (a : R) : Lin 0 (fun _ : Matrix ι ι R => a) :=
  ⟨fun _ _ => a, fun x => by simp [tupleKroneckerPower_apply]⟩

theorem lin_entry (a b : ι) : Lin 1 (fun x : Matrix ι ι R => x a b) := by
  refine ⟨fun i j => if i 0 = a ∧ j 0 = b then 1 else 0, fun x => ?_⟩
  simp only [tupleKroneckerPower_apply, Fin.prod_univ_one, ite_mul, one_mul, zero_mul]
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, Function.const_apply]
  rw [Finset.sum_eq_single a (fun i _ h => Finset.sum_eq_zero fun j _ => by simp [uniqueElim_const, h])
    (by simp)]
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp [uniqueElim_const]


theorem kroneckerPow_append {d e : ℕ} (x : Matrix ι ι R) (i j : Fin d → ι) (i' j' : Fin e → ι) :
    tupleKroneckerPower (d + e) x (Fin.append i i') (Fin.append j j') = tupleKroneckerPower d x i j * tupleKroneckerPower e x i' j' := by
  simp [tupleKroneckerPower_apply, Fin.prod_univ_add]

theorem lin_mul {d e : ℕ} {f g : Matrix ι ι R → R} (hf : Lin d f) (hg : Lin e g) :
    Lin (d + e) (fun x => f x * g x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  refine ⟨fun i j => c (fun k => i (Fin.castAdd e k)) (fun k => j (Fin.castAdd e k)) *
    c' (fun k => i (Fin.natAdd d k)) (fun k => j (Fin.natAdd d k)), fun x => ?_⟩
  show f x * g x = _
  rw [hc, hc', Finset.sum_mul_sum]
  rw [← (Fin.appendEquiv d e).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv d e).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  rw [show (Fin.appendEquiv d e) (i, i') = Fin.append i i' from rfl,
    show (Fin.appendEquiv d e) (j, j') = Fin.append j j' from rfl, kroneckerPow_append]
  ring

theorem lin_prod {α : Type} (s : Finset α) (e : α → ℕ) {f : α → Matrix ι ι R → R}
    (h : ∀ a ∈ s, Lin (e a) (f a)) : Lin (∑ a ∈ s, e a) (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lin_const (ι := ι) (1 : R)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact lin_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem lin_pow {d : ℕ} {f : Matrix ι ι R → R} (hf : Lin d f) (k : ℕ) : Lin (k * d) (fun x => f x ^ k) := by
  have := lin_prod (Finset.range k) (fun _ => d) (f := fun _ => f) fun _ _ => hf
  simpa using this

theorem lin_powEntry (k : ℕ) (a b : ι) : Lin k (fun x : Matrix ι ι R => (x ^ k) a b) := by
  induction k generalizing b with
  | zero => exact lin_congr (lin_const _) fun x => by simp [one_apply]; rfl
  | succ k ih =>
    refine lin_congr (lin_sum Finset.univ fun c _ => lin_mul (ih c) (lin_entry c b)) fun x => ?_
    rw [pow_succ, mul_apply]

theorem lin_tracePow (k : ℕ) : Lin k (fun x : Matrix ι ι R => (x ^ k).trace) :=
  lin_congr (lin_sum Finset.univ fun a _ => lin_powEntry k a a) fun x => by simp [trace]

theorem lin_det {n : ℕ} : Lin n (fun x : Matrix (Fin n) (Fin n) R => x.det) := by
  refine lin_congr (lin_sum Finset.univ fun σ _ => lin_smul ((Equiv.Perm.sign σ : ℤ) : R)
    (lin_cast (lin_prod Finset.univ (fun _ => 1) fun i _ => lin_entry (σ i) i) (by simp))) fun x => ?_
  rw [det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

theorem lin_kron {d : ℕ} {f g : Matrix ι ι R → R} (hf : Lin d f) (hg : Lin d g) :
    ∃ c : (Fin d → ι × ι) → (Fin d → ι × ι) → R, ∀ x y,
      f x * g y = ∑ i, ∑ j, c i j * tupleKroneckerPower d (kroneckerMap (· * ·) x y) i j := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => ι) (fun _ => ι)
  refine ⟨fun i j => c (e i).1 (e j).1 * c' (e i).2 (e j).2, fun x y => ?_⟩
  rw [hc, hc', Finset.sum_mul_sum, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_mul_sum, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Equiv.apply_symm_apply, tupleKroneckerPower_apply, kroneckerMap_apply, e, Finset.prod_mul_distrib]
  simp [Equiv.arrowProdEquivProdArrow]
  ring

end
end EichlerShimuraIwahori.TupleKroneckerPowers
end
section

open Matrix Polynomial
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.HankelSeparabilityCriterion
open EichlerShimuraIwahori.TupleKroneckerPowers
noncomputable section

section alg
variable {E : Type} [Field E] {n : ℕ}

def pol (M : Multiset E) : E[X] := (M.map fun α => X - C α).prod

theorem pol_eval (M : Multiset E) (t : E) : (pol M).eval t = (M.map fun α => t - α).prod := by
  simp [pol, eval_multiset_prod]

theorem pol_card {A : Matrix (Fin n) (Fin n) E} {M} (h : A.charpoly = pol M) : M.card = n := by
  have := congrArg natDegree h
  simpa [pol, natDegree_multiset_prod_X_sub_C_eq_card] using this.symm

theorem det_aeval [IsAlgClosed E] {A : Matrix (Fin n) (Fin n) E} {M} (h : A.charpoly = pol M) (p : E[X]) :
    (aeval A p).det = (M.map fun α => p.eval α).prod := by
  have hc := pol_card h
  have key : ∀ S : Multiset E, (aeval A (pol S)).det = (M.map fun α => (pol S).eval α).prod := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp [pol]
    | cons β S ih =>
      have e : pol (β ::ₘ S) = (X - C β) * pol S := by simp [pol]
      have e2 : (aeval A (X - C β)).det = (M.map fun α => α - β).prod := by
        have := Matrix.eval_charpoly A β
        rw [h, pol_eval] at this
        have e3 : aeval A (X - C β) = -(Matrix.scalar (Fin n) β - A) := by
          simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
        rw [e3, Matrix.det_neg, ← this, Fintype.card_fin, ← hc, ← Multiset.card_map (fun α => β - α),
          ← Multiset.prod_map_neg, Multiset.map_map]
        simp
      rw [e, map_mul, Matrix.det_mul, ih, e2, ← Multiset.prod_map_mul]; simp
  have e : p = C p.leadingCoeff * pol p.roots := (IsAlgClosed.splits p).eq_prod_roots
  rw [e, map_mul, Matrix.det_mul, key]
  simp [Multiset.prod_map_mul, hc, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

theorem charpoly_eq_of_det_scalar_sub [Infinite E] {A : Matrix (Fin n) (Fin n) E} {M : Multiset E}
    (h : ∀ t, (Matrix.scalar (Fin n) t - A).det = (M.map fun α => t - α).prod) : A.charpoly = pol M :=
  Polynomial.funext fun t => by rw [Matrix.eval_charpoly, h, pol_eval]

theorem charpoly_aeval_eq_map_roots [IsAlgClosed E] {A : Matrix (Fin n) (Fin n) E} {M} (h : A.charpoly = pol M) (p : E[X]) :
    (aeval A p).charpoly = pol (M.map fun α => p.eval α) := charpoly_eq_of_det_scalar_sub fun t => by
  have := det_aeval h (C t - p)
  simpa [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using this

theorem charpoly_pow_eq_map_roots [IsAlgClosed E] {A : Matrix (Fin n) (Fin n) E} {M} (h : A.charpoly = pol M) (f : ℕ) :
    (A ^ f).charpoly = pol (M.map (· ^ f)) := by simpa using charpoly_aeval_eq_map_roots h (X ^ f)

theorem charpoly_eq_prod_roots₂ [IsAlgClosed E] (A : Matrix (Fin n) (Fin n) E) : A.charpoly = pol A.charpoly.roots :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    (IsAlgClosed.card_roots_eq_natDegree)).symm

theorem tr_pow [IsAlgClosed E] (A : Matrix (Fin n) (Fin n) E) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow_eq_map_roots (charpoly_eq_prod_roots₂ A) k, pol,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem exists_enum (R : Multiset E) : ∃ r : Fin (Multiset.card R) → E, Finset.univ.val.map r = R := by
  induction R using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i => l.get (i.cast (by simp)), ?_⟩
    rw [Fin.univ_val_map]
    congr 1
    simp [List.ofFn_getElem]

end alg

section hank
variable {E : Type} [Field E] {n : ℕ}

def hankelTracePowers (x : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => (x ^ ((i : ℕ) + j)).trace

theorem sum_fin_id (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

theorem lin_det_hankel : Lin (n * (n - 1)) (fun x : Matrix (Fin n) (Fin n) E => (hankelTracePowers x).det) := by
  refine lin_congr (lin_sum Finset.univ fun (σ : Equiv.Perm (Fin n)) _ => lin_smul ((Equiv.Perm.sign σ : ℤ) : E)
    (lin_cast (lin_prod Finset.univ (fun i : Fin n => ((σ i : ℕ) + i)) fun i _ => lin_tracePow _) ?_)) fun x => ?_
  · rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i : Fin n => (i : ℕ)), sum_fin_id]
    have := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)
    omega
  · rw [det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl

theorem hankelTracePowers_eq_vandermonde (x : Matrix (Fin n) (Fin n) E) {r : Fin n → E}
    (hr : ∀ k : ℕ, (x ^ k).trace = ∑ l, r l ^ k) : hankelTracePowers x = (vandermonde r)ᵀ * vandermonde r := by
  ext i j
  simp only [hankelTracePowers, of_apply, mul_apply, transpose_apply, vandermonde_apply]
  rw [hr]; simp [pow_add]

theorem sep_iff [IsAlgClosed E] (x : Matrix (Fin n) (Fin n) E) :
    (hankelTracePowers x).det ≠ 0 ↔ x.charpoly.Separable := by
  have hc : Multiset.card x.charpoly.roots = n := pol_card (charpoly_eq_prod_roots₂ x)
  obtain ⟨r0, hr0⟩ := exists_enum x.charpoly.roots
  let r : Fin n → E := fun i => r0 (i.cast hc.symm)
  have hr : Finset.univ.val.map r = x.charpoly.roots := by
    rw [← hr0, show r = r0 ∘ finCongr hc.symm from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have ht : ∀ k : ℕ, (x ^ k).trace = ∑ l, r l ^ k := fun k => by
    rw [tr_pow, ← hr, Multiset.map_map]; rfl
  rw [hankelTracePowers_eq_vandermonde x ht, det_mul, det_transpose, ← nodup_roots_iff_of_splits (Matrix.charpoly_monic x).ne_zero
    (IsAlgClosed.splits _), ← hr, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  simp only [Finset.mem_val, Finset.mem_univ, true_implies, ne_eq, mul_self_eq_zero]
  exact det_vandermonde_ne_zero_iff

theorem lin_detector (n : ℕ) : ∃ c : (Fin (n * (n - 1)) → Fin n × Fin n) → (Fin (n * (n - 1)) → Fin n × Fin n) → E,
    ∀ x y : Matrix (Fin n) (Fin n) E, (hankelTracePowers x).det * y.det ^ (n - 1) =
      ∑ i, ∑ j, c i j * tupleKroneckerPower (n * (n - 1)) (kroneckerMap (· * ·) x y) i j :=
  lin_kron lin_det_hankel (lin_cast (lin_pow lin_det (n - 1)) (Nat.mul_comm _ _))

end hank
end
end EichlerShimuraIwahori.HankelSeparabilityCriterion
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.PluckerVectorScalar
open EichlerShimuraIwahori.TupleKroneckerPowers
noncomputable section
variable {F : Type} [Field F] {S : Type} {m : ℕ}

def plucker₂ (a : Fin m → S → F) (i : Fin m → S) : F := (Matrix.of fun k l => a l (i k)).det

def lap (a : Fin m → S → F) (t : Fin (m + 1) → S) (y : S → F) : F :=
  ∑ k : Fin (m + 1), (-1) ^ (k : ℕ) * y (t k) * plucker₂ a (t ∘ k.succAbove)

theorem lap_eq (a : Fin m → S → F) (t : Fin (m + 1) → S) (y : S → F) :
    lap a t y = (Matrix.of fun k l => (Fin.cons y a : Fin (m + 1) → S → F) l (t k)).det := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [of_apply, Fin.cons_zero, plucker₂]
  rfl

theorem lap_self (a : Fin m → S → F) (t : Fin (m + 1) → S) (l : Fin m) : lap a t (a l) = 0 := by
  rw [lap_eq]
  exact det_zero_of_column_eq (Fin.succ_ne_zero l).symm fun k => by simp

theorem lap_sub (a : Fin m → S → F) (t : Fin (m + 1) → S) (y : S → F) (c : Fin m → F) :
    lap a t (fun s => y s - ∑ l, c l * a l s) = lap a t y := by
  have h : ∀ l, lap a t (a l) = 0 := lap_self a t
  simp only [lap] at h ⊢
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k l => _), sub_eq_self]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := congrArg (c l * ·) (h l)
  simp only [mul_zero, Finset.mul_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem lap_tail (a : Fin m → S → F) (i : Fin m → S) (s0 : S) (v : S → F) (hv : ∀ k, v (i k) = 0) :
    lap a (Fin.cons s0 i) v = v s0 * plucker₂ a i := by
  rw [lap, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by simp [hv]]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, add_zero, Fin.succAbove_zero]
  rfl

theorem span_of_lap {a : Fin m → S → F} {i : Fin m → S} (hi : plucker₂ a i ≠ 0) {y : S → F}
    (h : ∀ s0, lap a (Fin.cons s0 i) y = 0) : ∃ c : Fin m → F, y = fun s => ∑ l, c l * a l s := by
  set A : Matrix (Fin m) (Fin m) F := Matrix.of fun k l => a l (i k)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hi
  refine ⟨A⁻¹ *ᵥ fun k => y (i k), funext fun s0 => ?_⟩
  have hv : ∀ k, (fun s => y s - ∑ l, (A⁻¹ *ᵥ fun k => y (i k)) l * a l s) (i k) = 0 := fun k => by
    have : (A *ᵥ (A⁻¹ *ᵥ fun k => y (i k))) k = y (i k) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
    simp only [mulVec, dotProduct, A, of_apply] at this
    simp only [sub_eq_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have := lap_tail a i s0 (fun s => y s - ∑ l, (A⁻¹ *ᵥ fun k => y (i k)) l * a l s) hv
  rw [lap_sub, h s0] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right hi)

theorem exists_minor (a : Fin m → S → F) (ha : LinearIndependent F a) : ∃ i, plucker₂ a i ≠ 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simp [plucker₂]⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih (Fin.tail a) (ha.comp _ (Fin.succ_injective _))
    by_contra hc
    push Not at hc
    have h : ∀ s0, lap (Fin.tail a) (Fin.cons s0 i) (a 0) = 0 := fun s0 => by
      rw [lap_eq, Fin.cons_self_tail]; exact hc _
    obtain ⟨c, hcy⟩ := span_of_lap hi h
    have := Fintype.linearIndependent_iff.1 ha (Fin.cons (-1) c) (by
      rw [Fin.sum_univ_succ]
      funext s
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, hcy]
      simp [Fin.tail]) 0
    simp at this

theorem span_of_scalar {a b : Fin m → S → F} {i : Fin m → S} (hi : plucker₂ a i ≠ 0) {c : F} (hc : c ≠ 0)
    (h : ∀ j, plucker₂ b j = c * plucker₂ a j) (l : Fin m) : ∃ e : Fin m → F, b l = fun s => ∑ l', e l' * a l' s := by
  refine span_of_lap hi fun s0 => ?_
  have h1 := lap_self b (Fin.cons s0 i) l
  simp only [lap, h] at h1
  have : c * lap a (Fin.cons s0 i) (b l) = 0 := by
    rw [← h1, lap, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hc

section act
variable [Fintype S] [DecidableEq S]

theorem kroneckerPow_mulVec_plk (L : Matrix S S F) (a : Fin m → S → F) :
    tupleKroneckerPower m L *ᵥ plucker₂ a = plucker₂ (fun l => L *ᵥ a l) := by
  funext i
  have e : plucker₂ (fun l => L *ᵥ a l) i = detRowAlternating (fun k => ∑ s, L (i k) s • fun l => a l s) := by
    simp only [plucker₂]; congr 1; ext k l; simp [mulVec, dotProduct, Finset.sum_apply]
  rw [e, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap, tupleKroneckerPower_apply, smul_eq_mul]
  rfl

theorem plk_mulVec_eq_det_mul (L : Matrix S S F) (a : Fin m → S → F) (C : Matrix (Fin m) (Fin m) F)
    (h : ∀ l, L *ᵥ a l = fun s => ∑ l', C l' l * a l' s) (i : Fin m → S) :
    plucker₂ (fun l => L *ᵥ a l) i = C.det * plucker₂ a i := by
  simp only [plucker₂, h]
  rw [mul_comm, ← det_mul]
  congr 1; ext k l; simp [mul_apply, mul_comm]

end act
end
end EichlerShimuraIwahori.PluckerVectorScalar
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.VectorizedLeftMultiplication
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.PluckerVectorScalar
noncomputable section
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

def vec (x : Matrix ι ι F) : ι × ι → F := fun s => x s.1 s.2

def lm (M : Matrix ι ι F) : Matrix (ι × ι) (ι × ι) F := kroneckerMap (· * ·) M 1

theorem lm_vec (M x : Matrix ι ι F) : lm M *ᵥ vec x = vec (M * x) := by
  funext s
  simp only [lm, vec, mulVec, dotProduct, kroneckerMap_apply, mul_apply, Fintype.sum_prod_type, one_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [mul_ite, ite_mul]

theorem lm_mul (M N : Matrix ι ι F) : lm (M * N) = lm M * lm N := by
  rw [lm, lm, lm, ← mul_kronecker_mul, mul_one]

theorem lm_one : lm (1 : Matrix ι ι F) = 1 := by
  rw [lm, one_kronecker_one]

theorem vec_injective : Function.Injective (vec : Matrix ι ι F → ι × ι → F) := fun x y h => by
  ext i j; exact congrFun h (i, j)

def vecLinearMap₂ : Matrix ι ι F →ₗ[F] ι × ι → F where
  toFun := vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G : Type} [Group G] (Γ Γi : Subgroup G) (T : G → Matrix ι ι F)

def Asp : Submodule F (Matrix ι ι F) := Submodule.span F (T '' (Γi : Set G))

variable {Γ Γi T}
variable (hT : ∀ g ∈ Γ, ∀ h ∈ Γ, T (g * h) = T g * T h) (hle : Γi ≤ Γ)
  (hn : ∀ g ∈ Γ, ∀ h ∈ Γi, g⁻¹ * h * g ∈ Γi)

include hT hle in
theorem mul_mem {h : G} (hh : h ∈ Γi) {x : Matrix ι ι F} (hx : x ∈ Asp Γi T) : T h * x ∈ Asp Γi T := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h', hh', rfl⟩ := hy
    rw [← hT h (hle hh) h' (hle hh')]
    exact Submodule.subset_span ⟨_, Γi.mul_mem hh hh', rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy

include hT hle hn in
theorem conj_mem {g : G} (hg : g ∈ Γ) {x : Matrix ι ι F} (hx : x ∈ Asp Γi T) : T g⁻¹ * x * T g ∈ Asp Γi T := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h', hh', rfl⟩ := hy
    rw [← hT _ (Γ.inv_mem hg) h' (hle hh'), ← hT _ (Γ.mul_mem (Γ.inv_mem hg) (hle hh')) g hg]
    exact Submodule.subset_span ⟨_, hn g hg h' hh', rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hy

open Classical in
variable (Γi T) in
def lmA (h : G) : Asp Γi T →ₗ[F] Asp Γi T :=
  if hh : h ∈ Γi ∧ ∀ x ∈ Asp Γi T, T h * x ∈ Asp Γi T then
    (LinearMap.mulLeft F (T h)).restrict fun x hx => hh.2 x hx
  else 0

include hT hle in
theorem leftMulOnSpan_apply {h : G} (hh : h ∈ Γi) (x : Asp Γi T) : (lmA Γi T h x : Matrix ι ι F) = T h * x := by
  rw [lmA, dif_pos ⟨hh, fun x hx => mul_mem hT hle hh hx⟩]
  rfl

variable (Γi T) in
def eta (h : G) : F := LinearMap.det (lmA Γi T h)

include hT hle hn in
theorem eta_conj (h1 : T 1 = 1) {g : G} (hg : g ∈ Γ) {h : G} (hh : h ∈ Γi) : eta Γi T (g⁻¹ * h * g) = eta Γi T h := by
  have ginv : T g⁻¹ * T g = 1 := by rw [← hT _ (Γ.inv_mem hg) _ hg, inv_mul_cancel, h1]
  have gg : T g * T g⁻¹ = 1 := by rw [← hT _ hg _ (Γ.inv_mem hg), mul_inv_cancel, h1]
  let e : Asp Γi T ≃ₗ[F] Asp Γi T :=
    { toFun := fun x => ⟨T g⁻¹ * x * T g, conj_mem hT hle hn hg x.2⟩
      invFun := fun x => ⟨T g⁻¹⁻¹ * x * T g⁻¹, conj_mem hT hle hn (Γ.inv_mem hg) x.2⟩
      map_add' := fun x y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c x => Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])
      left_inv := fun x => Subtype.ext (by
        simp only [inv_inv, ← Matrix.mul_assoc, gg, Matrix.one_mul]
        rw [Matrix.mul_assoc, gg, Matrix.mul_one])
      right_inv := fun x => Subtype.ext (by
        simp only [inv_inv, ← Matrix.mul_assoc, ginv, Matrix.one_mul]
        rw [Matrix.mul_assoc, ginv, Matrix.mul_one]) }
  have hc : lmA Γi T (g⁻¹ * h * g) = (e : Asp Γi T →ₗ[F] Asp Γi T) ∘ₗ lmA Γi T h ∘ₗ
      (e.symm : Asp Γi T →ₗ[F] Asp Γi T) := by
    ext x : 1
    apply Subtype.ext
    rw [leftMulOnSpan_apply hT hle (hn g hg h hh)]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    change _ = T g⁻¹ * (lmA Γi T h (e.symm x) : Matrix ι ι F) * T g
    rw [leftMulOnSpan_apply hT hle hh]
    change _ = T g⁻¹ * (T h * (T g⁻¹⁻¹ * (x : Matrix ι ι F) * T g⁻¹)) * T g
    rw [inv_inv, hT _ (Γ.mul_mem (Γ.inv_mem hg) (hle hh)) _ hg, hT _ (Γ.inv_mem hg) _ (hle hh)]
    simp only [Matrix.mul_assoc, ginv, Matrix.mul_one]
  rw [eta, hc, LinearMap.det_conj, eta]

variable (Γi T) in
abbrev dA : ℕ := Module.finrank F (Asp Γi T)
variable (Γi T) in
def bas : Module.Basis (Fin (dA Γi T)) F (Asp Γi T) := Module.finBasis F _
variable (Γi T) in
def av : Fin (dA Γi T) → ι × ι → F := fun l => vec (bas Γi T l : Matrix ι ι F)
variable (Γi T) in
def om : (Fin (dA Γi T) → ι × ι) → F := plucker₂ (av Γi T)
variable (Γi T) in
def KroneckerPowerRep (g : G) : Matrix (Fin (dA Γi T) → ι × ι) (Fin (dA Γi T) → ι × ι) F := tupleKroneckerPower (dA Γi T) (lm (T g))

include hT in
theorem yr_map_mul {g h : G} (hg : g ∈ Γ) (hh : h ∈ Γ) : KroneckerPowerRep Γi T (g * h) = KroneckerPowerRep Γi T g * KroneckerPowerRep Γi T h := by
  rw [KroneckerPowerRep, hT g hg h hh, lm_mul, kroneckerPow_mul]; rfl

theorem yr_map_one (h1 : T 1 = 1) : KroneckerPowerRep Γi T 1 = 1 := by rw [KroneckerPowerRep, h1, lm_one, kroneckerPow_one]

include hT hle in
theorem yr_mulVec_om_eq_eta_smul {h : G} (hh : h ∈ Γi) : KroneckerPowerRep Γi T h *ᵥ om Γi T = eta Γi T h • om Γi T := by
  rw [KroneckerPowerRep, om, kroneckerPow_mulVec_plk]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, eta, ← LinearMap.det_toMatrix (bas Γi T)]
  refine plk_mulVec_eq_det_mul _ _ _ (fun l => ?_) i
  rw [av, lm_vec, ← leftMulOnSpan_apply hT hle hh]
  conv_lhs => rw [← (bas Γi T).sum_repr (lmA Γi T h (bas Γi T l))]
  funext s
  simp only [vec, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    LinearMap.toMatrix_apply, av]

include hT hle hn in
theorem yr_mulVec_translate_eq_eta_smul (h1 : T 1 = 1) {g h : G} (hg : g ∈ Γ) (hh : h ∈ Γi) :
    KroneckerPowerRep Γi T h *ᵥ (KroneckerPowerRep Γi T g *ᵥ om Γi T) = eta Γi T h • (KroneckerPowerRep Γi T g *ᵥ om Γi T) := by
  have hc := hn g hg h hh
  have e : KroneckerPowerRep Γi T h * KroneckerPowerRep Γi T g = KroneckerPowerRep Γi T g * KroneckerPowerRep Γi T (g⁻¹ * h * g) := by
    rw [← yr_map_mul hT (hle hh) hg, ← yr_map_mul hT hg (hle hc)]
    congr 1; group
  rw [mulVec_mulVec, e, ← mulVec_mulVec, yr_mulVec_om_eq_eta_smul hT hle hc, eta_conj hT hle hn h1 hg hh, mulVec_smul]

theorem linearIndependent_av : LinearIndependent F (av Γi T) := by
  have := (bas Γi T).linearIndependent.map' ((vecLinearMap₂ : Matrix ι ι F →ₗ[F] _) ∘ₗ (Asp Γi T).subtype)
    (LinearMap.ker_eq_bot.2 (vec_injective.comp Subtype.val_injective))
  exact this

theorem omega_ne_zero₂ : om Γi T ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := exists_minor _ (linearIndependent_av (Γi := Γi) (T := T))
  exact hi (congrFun h i)

include hT hle in
theorem mem_of_scalar (h1 : T 1 = 1) {g : G} (hg : g ∈ Γ) {c : F}
    (hc : KroneckerPowerRep Γi T g *ᵥ om Γi T = c • om Γi T) : T g ∈ Asp Γi T := by
  obtain ⟨i, hi⟩ := exists_minor _ (linearIndependent_av (Γi := Γi) (T := T))
  have c0 : c ≠ 0 := by
    rintro rfl
    have e : KroneckerPowerRep Γi T g⁻¹ *ᵥ (KroneckerPowerRep Γi T g *ᵥ om Γi T) = om Γi T := by
      rw [mulVec_mulVec, ← yr_map_mul hT (Γ.inv_mem hg) hg, inv_mul_cancel, yr_map_one h1, one_mulVec]
    rw [hc, zero_smul, mulVec_zero] at e
    exact omega_ne_zero₂ e.symm
  have hb : ∀ j, plucker₂ (fun l => lm (T g) *ᵥ av Γi T l) j = c * plucker₂ (av Γi T) j := fun j => by
    rw [← kroneckerPow_mulVec_plk]; exact congrFun hc j
  have hl : ∀ l, T g * (bas Γi T l : Matrix ι ι F) ∈ Asp Γi T := fun l => by
    obtain ⟨e, he⟩ := span_of_scalar hi c0 hb l
    have : T g * (bas Γi T l : Matrix ι ι F) = ∑ l', e l' • (bas Γi T l' : Matrix ι ι F) := by
      refine vec_injective ?_
      rw [← lm_vec]
      refine (congrArg (fun f => f) (show lm (T g) *ᵥ av Γi T l = _ from he)).trans ?_
      funext s
      simp [vec, av, Matrix.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (bas Γi T l').2
  have hx : ∀ x ∈ Asp Γi T, T g * x ∈ Asp Γi T := fun x hx => by
    have := (bas Γi T).sum_repr ⟨x, hx⟩
    have e := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    rw [← e, Matrix.mul_sum]
    exact Submodule.sum_mem _ fun l _ => by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ (hl l)
  have one : (1 : Matrix ι ι F) ∈ Asp Γi T := h1 ▸ Submodule.subset_span ⟨1, Γi.one_mem, rfl⟩
  simpa using hx 1 one

end
end EichlerShimuraIwahori.VectorizedLeftMultiplication
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.StableSpanScalarAction
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.PluckerVectorScalar EichlerShimuraIwahori.VectorizedLeftMultiplication
noncomputable section
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [Group G] {Γ Γi : Subgroup G} {T : G → Matrix ι ι F}

variable (Γ Γi T) in
def Ysp : Submodule F ((Fin (dA Γi T) → ι × ι) → F) :=
  Submodule.span F ((fun g => KroneckerPowerRep Γi T g *ᵥ om Γi T) '' (Γ : Set G))

variable (hT : ∀ g ∈ Γ, ∀ h ∈ Γ, T (g * h) = T g * T h) (hle : Γi ≤ Γ)
  (hn : ∀ g ∈ Γ, ∀ h ∈ Γi, g⁻¹ * h * g ∈ Γi) (h1 : T 1 = 1)

include hT in
theorem Ysp_stable {g : G} (hg : g ∈ Γ) {v} (hv : v ∈ Ysp Γ Γi T) : KroneckerPowerRep Γi T g *ᵥ v ∈ Ysp Γ Γi T := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g', hg', rfl⟩ := hy
    rw [mulVec_mulVec, ← yr_map_mul hT hg hg']
    exact Submodule.subset_span ⟨_, Γ.mul_mem hg hg', rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ c hy

include hT hle hn h1 in
theorem Ysp_scalar {h : G} (hh : h ∈ Γi) {v} (hv : v ∈ Ysp Γ Γi T) : KroneckerPowerRep Γi T h *ᵥ v = eta Γi T h • v := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g', hg', rfl⟩ := hy
    exact yr_mulVec_translate_eq_eta_smul hT hle hn h1 hg' hh
  | zero => simp
  | add y z _ _ hy hz => rw [mulVec_add, hy, hz, smul_add]
  | smul c y _ hy => rw [mulVec_smul, hy, smul_comm]

theorem omega_mem_subspace (h1 : T 1 = 1) : om Γi T ∈ Ysp Γ Γi T :=
  Submodule.subset_span ⟨1, Γ.one_mem, by simp [yr_map_one h1]⟩

variable (Γ Γi T) in
abbrev auxSpaceFinrank : ℕ := Module.finrank F (Ysp Γ Γi T)
variable (Γ Γi T) in
def bY : Module.Basis (Fin (auxSpaceFinrank Γ Γi T)) F (Ysp Γ Γi T) := Module.finBasis F _
variable (Γ Γi T) in
def BasisColumnMatrix₂ : Matrix (Fin (dA Γi T) → ι × ι) (Fin (auxSpaceFinrank Γ Γi T)) F := Matrix.of fun s l => (bY Γ Γi T l : _ → F) s

open Classical in
variable (Γ Γi T) in
def restrictedKroneckerAction (g : G) : Ysp Γ Γi T →ₗ[F] Ysp Γ Γi T :=
  if hg : g ∈ Γ ∧ ∀ v ∈ Ysp Γ Γi T, KroneckerPowerRep Γi T g *ᵥ v ∈ Ysp Γ Γi T then
    (mulVecLin (KroneckerPowerRep Γi T g)).restrict fun v hv => hg.2 v hv
  else LinearMap.id

include hT in
theorem restrictedKroneckerAction_apply {g : G} (hg : g ∈ Γ) (v : Ysp Γ Γi T) : (restrictedKroneckerAction Γ Γi T g v : _ → F) = KroneckerPowerRep Γi T g *ᵥ v := by
  rw [restrictedKroneckerAction, dif_pos ⟨hg, fun v hv => Ysp_stable hT hg hv⟩]
  rfl

variable (Γ Γi T) in
def tau (g : G) : Matrix (Fin (auxSpaceFinrank Γ Γi T)) (Fin (auxSpaceFinrank Γ Γi T)) F := LinearMap.toMatrix (bY Γ Γi T) (bY Γ Γi T) (restrictedKroneckerAction Γ Γi T g)

include hT in
theorem tau_mul {g h : G} (hg : g ∈ Γ) (hh : h ∈ Γ) : tau Γ Γi T (g * h) = tau Γ Γi T g * tau Γ Γi T h := by
  rw [tau, tau, tau, ← LinearMap.toMatrix_mul]
  congr 1
  ext v : 1
  apply Subtype.ext
  rw [restrictedKroneckerAction_apply hT (Γ.mul_mem hg hh), yr_map_mul hT hg hh, ← mulVec_mulVec, Module.End.mul_apply,
    restrictedKroneckerAction_apply hT hg, restrictedKroneckerAction_apply hT hh]

include hT in
theorem tau_one (h1 : T 1 = 1) : tau Γ Γi T 1 = 1 := by
  rw [tau, ← LinearMap.toMatrix_id (bY Γ Γi T)]
  congr 1
  ext v : 1
  apply Subtype.ext
  rw [restrictedKroneckerAction_apply hT Γ.one_mem, yr_map_one h1, one_mulVec]; rfl

include hT hle hn h1 in
theorem tau_scalar {h : G} (hh : h ∈ Γi) : tau Γ Γi T h = eta Γi T h • 1 := by
  have e : restrictedKroneckerAction Γ Γi T h = eta Γi T h • LinearMap.id := by
    ext v : 1
    apply Subtype.ext
    rw [restrictedKroneckerAction_apply hT (hle hh), Ysp_scalar hT hle hn h1 hh v.2]; rfl
  rw [tau, e, LinearEquiv.map_smul, LinearMap.toMatrix_id]

include hT in
theorem kroneckerPowerRep_mul_basisColumnMatrix {g : G} (hg : g ∈ Γ) : KroneckerPowerRep Γi T g * BasisColumnMatrix₂ Γ Γi T = BasisColumnMatrix₂ Γ Γi T * tau Γ Γi T g := by
  ext s l
  have e := (bY Γ Γi T).sum_repr (restrictedKroneckerAction Γ Γi T g (bY Γ Γi T l))
  have e2 := congrFun (congrArg Subtype.val e) s
  rw [restrictedKroneckerAction_apply hT hg] at e2
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
  simp only [mul_apply, BasisColumnMatrix₂, of_apply, tau, LinearMap.toMatrix_apply]
  rw [show (∑ j, KroneckerPowerRep Γi T g s j * (bY Γ Γi T l : _ → F) j) = (KroneckerPowerRep Γi T g *ᵥ (bY Γ Γi T l : _ → F)) s from rfl, ← e2]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mm_mulVec_injective : Function.Injective (BasisColumnMatrix₂ Γ Γi T).mulVec := by
  intro x y e
  have li := ((bY Γ Γi T).linearIndependent.map' (Ysp Γ Γi T).subtype (Submodule.ker_subtype _))
  refine (Fintype.linearIndependent_iff.1 li (x - y) ?_) |> fun h => funext fun l => sub_eq_zero.1 (h l)
  funext s
  have := congrFun e s
  simp only [mulVec, dotProduct, BasisColumnMatrix₂, of_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_eq_mul,
    Submodule.subtype_apply, Function.comp_apply, Pi.zero_apply]
  rw [sub_eq_zero]
  simpa [mul_comm] using this

include hT in
theorem yr_mulVec_om_of_tau_eq_smul_one (h1 : T 1 = 1) {g : G} (hg : g ∈ Γ) {c : F} (h : tau Γ Γi T g = c • 1) :
    KroneckerPowerRep Γi T g *ᵥ om Γi T = c • om Γi T := by
  have e : restrictedKroneckerAction Γ Γi T g = c • LinearMap.id := by
    apply (LinearMap.toMatrix (bY Γ Γi T) (bY Γ Γi T)).injective
    rw [← tau, h, LinearEquiv.map_smul, LinearMap.toMatrix_id]
  have := congrArg Subtype.val (LinearMap.congr_fun e ⟨_, omega_mem_subspace h1⟩)
  rw [restrictedKroneckerAction_apply hT hg] at this
  simpa using this

end
end EichlerShimuraIwahori.StableSpanScalarAction
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.KroneckerScalarCriterion
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.PluckerVectorScalar EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction
noncomputable section

section ad
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem kron_vec (X Y W : Matrix κ κ F) :
    kroneckerMap (· * ·) X Yᵀ *ᵥ EichlerShimuraIwahori.VectorizedLeftMultiplication.vec W = EichlerShimuraIwahori.VectorizedLeftMultiplication.vec (X * W * Y) := by
  funext s
  simp only [EichlerShimuraIwahori.VectorizedLeftMultiplication.vec, mulVec, dotProduct, kroneckerMap_apply, transpose_apply, mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

theorem scalar_of_kron {X Y : Matrix κ κ F} (hXY : Y * X = 1) (h : kroneckerMap (· * ·) X Yᵀ = 1) :
    ∃ c : F, X = c • 1 := by
  have hW : ∀ W : Matrix κ κ F, X * W * Y = W := fun W => by
    apply vec_injective
    rw [← kron_vec, h, one_mulVec]
  have hc : ∀ W : Matrix κ κ F, X * W = W * X := fun W => by
    have := congrArg (· * X) (hW W)
    simp only [Matrix.mul_assoc, hXY, Matrix.mul_one] at this
    exact this
  obtain ⟨c, hc'⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (hc _).symm
  exact ⟨c, by rw [← hc']; ext i j; simp [scalar_apply, diagonal_apply, one_apply]⟩

end ad

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [Group G] {Γ Γi : Subgroup G} {T : G → Matrix ι ι F}

variable (Γ Γi T) in
def ConjugationKroneckerRep (g : G) : Matrix (Fin (auxSpaceFinrank Γ Γi T) × Fin (auxSpaceFinrank Γ Γi T)) (Fin (auxSpaceFinrank Γ Γi T) × Fin (auxSpaceFinrank Γ Γi T)) F :=
  kroneckerMap (· * ·) (tau Γ Γi T g) (tau Γ Γi T g⁻¹)ᵀ

variable (hT : ∀ g ∈ Γ, ∀ h ∈ Γ, T (g * h) = T g * T h) (hle : Γi ≤ Γ)
  (hn : ∀ g ∈ Γ, ∀ h ∈ Γi, g⁻¹ * h * g ∈ Γi) (h1 : T 1 = 1)

include hT in
theorem zr_map_mul {g h : G} (hg : g ∈ Γ) (hh : h ∈ Γ) : ConjugationKroneckerRep Γ Γi T (g * h) = ConjugationKroneckerRep Γ Γi T g * ConjugationKroneckerRep Γ Γi T h := by
  rw [ConjugationKroneckerRep, ConjugationKroneckerRep, ConjugationKroneckerRep, ← mul_kronecker_mul, _root_.mul_inv_rev, tau_mul hT hg hh, tau_mul hT (Γ.inv_mem hh) (Γ.inv_mem hg),
    transpose_mul]

include hT h1 in
theorem tau_inv {g : G} (hg : g ∈ Γ) : tau Γ Γi T g⁻¹ * tau Γ Γi T g = 1 := by
  rw [← tau_mul hT (Γ.inv_mem hg) hg, inv_mul_cancel, tau_one hT h1]

include hT hle hn h1 in
theorem zr_eq_one_of_mem {h : G} (hh : h ∈ Γi) : ConjugationKroneckerRep Γ Γi T h = 1 := by
  have e := tau_inv (Γi := Γi) hT h1 (hle hh)
  rw [tau_scalar hT hle hn h1 (Γi.inv_mem hh), tau_scalar hT hle hn h1 hh, smul_mul_smul, Matrix.mul_one] at e
  rw [ConjugationKroneckerRep, tau_scalar hT hle hn h1 hh, tau_scalar hT hle hn h1 (Γi.inv_mem hh), transpose_smul, transpose_one,
    smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, mul_comm, ← one_kronecker_one, ← kronecker_smul, e]

include hT hle hn h1 in
theorem mem_span_of_conjugationKroneckerRep_eq_one {g : G} (hg : g ∈ Γ) (h : ConjugationKroneckerRep Γ Γi T g = 1) : T g ∈ Asp Γi T := by
  obtain ⟨c, hc⟩ := scalar_of_kron (tau_inv hT h1 hg) h
  exact mem_of_scalar hT hle h1 hg (yr_mulVec_om_of_tau_eq_smul_one hT h1 hg hc)

end
end EichlerShimuraIwahori.KroneckerScalarCriterion
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.NonSeparableElementsSpan
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.HankelSeparabilityCriterion EichlerShimuraIwahori.VectorizedLeftMultiplication
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def rho (r : Rep n (Ol p)) (g : G) : Matrix (Fin n) (Fin n) (Ql p) := (gen r g).val

def GaloisIntersection (k K : Fld) : Subgroup G := Gal k ⊓ Gal K

variable (p) in
def CyclotomicKernelSubgroup₂ (k K : Fld) : Subgroup G where
  carrier := {g | g ∈ GaloisIntersection k K ∧ eps p g = 1}
  mul_mem' := fun ha hb => ⟨(GaloisIntersection k K).mul_mem ha.1 hb.1, by rw [LocalLiftingRing.B.eps_mul, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨(GaloisIntersection k K).one_mem, LocalLiftingRing.B.eps_one⟩
  inv_mem' := fun {a} ha => ⟨(GaloisIntersection k K).inv_mem ha.1, by
    have := LocalLiftingRing.B.eps_mul (l := p) a⁻¹ a
    rw [inv_mul_cancel, LocalLiftingRing.B.eps_one, ha.2, mul_one] at this
    exact this.symm⟩

theorem Gi_le (k K : Fld) : CyclotomicKernelSubgroup₂ p k K ≤ GaloisIntersection k K := fun _ h => h.1

theorem Gi_normal (k K : Fld) : ∀ g ∈ GaloisIntersection k K, ∀ h ∈ CyclotomicKernelSubgroup₂ p k K, g⁻¹ * h * g ∈ CyclotomicKernelSubgroup₂ p k K := fun g hg h hh => by
  refine ⟨(GaloisIntersection k K).mul_mem ((GaloisIntersection k K).mul_mem ((GaloisIntersection k K).inv_mem hg) hh.1) hg, ?_⟩
  have e : eps p g⁻¹ * eps p g = 1 := by rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel, LocalLiftingRing.B.eps_one]
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, hh.2, mul_one, e]

variable (n) in
abbrev dd : ℕ := n * (n - 1)

def Tm (r : Rep n (Ol p)) (g : G) : Matrix (Fin (dd n) → Fin n × Fin n) (Fin (dd n) → Fin n × Fin n) (Ql p) :=
  tupleKroneckerPower (dd n) (kroneckerMap (· * ·) (rho r g) (rho r g⁻¹)ᵀ)

variable {k K : Fld} {r : Rep n (Ol p)}

theorem rho_mul (hr : IsRep (Gal k) r) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    rho r (a * b) = rho r a * rho r b := by
  simp only [rho, hr.1.gen a ha b hb, Units.val_mul]

theorem rho_one (hr : IsRep (Gal k) r) : rho r 1 = 1 := by
  simp only [rho, hr.1.gen.one, Units.val_one]

theorem rho_inv (hr : IsRep (Gal k) r) {g : G} (hg : g ∈ Gal k) : rho r g * rho r g⁻¹ = 1 := by
  rw [← rho_mul hr hg ((Gal k).inv_mem hg), mul_inv_cancel, rho_one hr]

theorem rho_inv' (hr : IsRep (Gal k) r) {g : G} (hg : g ∈ Gal k) : rho r g⁻¹ * rho r g = 1 := by
  rw [← rho_mul hr ((Gal k).inv_mem hg) hg, inv_mul_cancel, rho_one hr]

theorem repMatrix_mul_galoisIntersection (hr : IsRep (Gal k) r) : ∀ g ∈ GaloisIntersection k K, ∀ h ∈ GaloisIntersection k K, Tm r (g * h) = Tm r g * Tm r h := by
  intro g hg h hh
  rw [Tm, Tm, Tm, ← kroneckerPow_mul, ← mul_kronecker_mul, _root_.mul_inv_rev, rho_mul hr hg.1 hh.1,
    rho_mul hr ((Gal k).inv_mem hh.1) ((Gal k).inv_mem hg.1), transpose_mul]

theorem repMatrix_one (hr : IsRep (Gal k) r) : Tm r 1 = 1 := by
  rw [Tm, inv_one, rho_one hr, transpose_one, one_kronecker_one, kroneckerPow_one]

def lam (c : (Fin (dd n) → Fin n × Fin n) → (Fin (dd n) → Fin n × Fin n) → Ql p) :
    Matrix (Fin (dd n) → Fin n × Fin n) (Fin (dd n) → Fin n × Fin n) (Ql p) →ₗ[Ql p] Ql p where
  toFun X := ∑ i, ∑ j, c i j * X i j
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a X := by simp [Finset.mul_sum, mul_left_comm]

theorem not_sep_of_mem (hr : IsRep (Gal k) r) (hno : ∀ h ∈ CyclotomicKernelSubgroup₂ p k K, ¬ (rho r h).charpoly.Separable)
    {g : G} (hg : g ∈ Gal k) (hT : Tm r g ∈ Asp (CyclotomicKernelSubgroup₂ p k K) (Tm r)) : ¬ (rho r g).charpoly.Separable := by
  obtain ⟨c, hc⟩ := lin_detector (E := Ql p) n
  have hv : ∀ h ∈ Gal k, lam c (Tm r h) = (hankelTracePowers (rho r h)).det * ((rho r h⁻¹)ᵀ).det ^ (n - 1) := fun h _ =>
    (hc _ _).symm
  have h0 : ∀ X ∈ Asp (CyclotomicKernelSubgroup₂ p k K) (Tm r), lam c X = 0 := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, hh, rfl⟩ := hy
      have e : (hankelTracePowers (rho r h)).det = 0 := by
        by_contra ne; exact hno h hh ((sep_iff _).1 ne)
      rw [hv h hh.1.1, e, zero_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  have e := h0 _ hT
  rw [hv g hg, det_transpose] at e
  have hd : (rho r g⁻¹).det ≠ 0 := by
    intro z
    have := congrArg det (rho_inv' hr hg)
    rw [det_mul, z, zero_mul, det_one] at this
    exact zero_ne_one this
  rw [← sep_iff]
  intro ne
  exact mul_ne_zero ne (pow_ne_zero _ hd) e

end
end EichlerShimuraIwahori.NonSeparableElementsSpan
end
section

open Matrix PadicHodge PadicHodge.G PadicHodge.W
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.WeightEigenbasisDual
open EichlerShimuraIwahori.TupleKroneckerPowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def HasWeightEigenbasis {κ : Type} [Fintype κ] [DecidableEq κ] (f : Γ p → Matrix κ κ (Qp p)) (δ : Γ p) (w : κ → ℤ) : Prop :=
  ∃ (U : Subgroup (Γ p)) (A A' : Matrix κ κ ℂ_[p]), IsOpen (U : Set (Γ p)) ∧ A * A' = 1 ∧ ∀ g ∈ U,
    (f g).map (cI δ) * A.map (σC g) * diagonal (fun l => eC g ^ w l) = A

theorem hbg_val_of_hb {n : ℕ} {ρ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (h : HasWeightEigenbasis₂ ρ δ a) :
    HasWeightEigenbasis (fun g => (ρ g).val) δ a := by
  obtain ⟨U, A, hU, hA⟩ := h
  exact ⟨U, A.val, A⁻¹.val, hU, by simp, hA⟩

theorem repEigenbasis_of_hasWeightEigenbasis {n : ℕ} {ρ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (h : HasWeightEigenbasis (fun g => (ρ g).val) δ a) :
    HasWeightEigenbasis₂ ρ δ a := by
  obtain ⟨U, A, A', hU, hA, e⟩ := h
  exact ⟨U, ⟨A, A', hA, mul_eq_one_comm.1 hA⟩, hU, e⟩

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

theorem hasWeightEigenbasis_congr {f f' : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ} {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, f g = f' g) (h : HasWeightEigenbasis f δ w) : HasWeightEigenbasis f' δ w := by
  obtain ⟨U, A, A', hU, hA, h⟩ := h
  exact ⟨U ⊓ H, A, A', hU.inter hH, hA, fun g hg => by rw [← e g hg.2]; exact h g hg.1⟩

theorem hasWeightEigenbasis_reindex {f : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ} (e : κ ≃ κ') (h : HasWeightEigenbasis f δ w) :
    HasWeightEigenbasis (fun g => reindex e e (f g)) δ (w ∘ e.symm) := by
  obtain ⟨U, A, A', hU, hA, h⟩ := h
  refine ⟨U, reindex e e A, reindex e e A', hU, ?_, fun g hg => ?_⟩
  · simp only [reindex_apply]; rw [submatrix_mul_equiv, hA, submatrix_one_equiv]
  · simp only [reindex_apply, Function.comp_def]
    rw [show (diagonal fun l => eC g ^ w (e.symm l)) = (diagonal fun l => eC g ^ w l).submatrix e.symm e.symm from
      (submatrix_diagonal_equiv (fun l => eC g ^ w l) e.symm).symm, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
      submatrix_mul_equiv, h g hg]

theorem map_kron {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (A : Matrix κ κ R) (B : Matrix κ' κ' R) :
    (kroneckerMap (· * ·) A B).map σ = kroneckerMap (· * ·) (A.map σ) (B.map σ) := by
  ext i j; simp

theorem hasWeightEigenbasis_kronecker {f : Γ p → Matrix κ κ (Qp p)} {f' : Γ p → Matrix κ' κ' (Qp p)} {δ : Γ p} {w : κ → ℤ}
    {w' : κ' → ℤ} (h : HasWeightEigenbasis f δ w) (h' : HasWeightEigenbasis f' δ w') :
    HasWeightEigenbasis (fun g => kroneckerMap (· * ·) (f g) (f' g)) δ (fun x => w x.1 + w' x.2) := by
  obtain ⟨U, A, A', hU, hA, h⟩ := h
  obtain ⟨V, B, B', hV, hB, h'⟩ := h'
  refine ⟨U ⊓ V, kroneckerMap (· * ·) A B, kroneckerMap (· * ·) A' B', hU.inter hV,
    by rw [← mul_kronecker_mul, hA, hB, one_kronecker_one], fun g hg => ?_⟩
  have e : (diagonal fun x : κ × κ' => eC g ^ (w x.1 + w' x.2)) =
      kroneckerMap (· * ·) (diagonal fun l => eC g ^ w l) (diagonal fun l => eC g ^ w' l) := by
    rw [diagonal_kronecker_diagonal]
    congr 1; funext x; exact zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g) _ _
  rw [map_kron, map_kron, e, ← mul_kronecker_mul, ← mul_kronecker_mul, h g hg.1, h' g hg.2]

theorem prod_zpow_cyclotomic (g : Γ p) : ∀ {d : ℕ} (v : Fin d → ℤ), ∏ t, eC g ^ v t = eC g ^ ∑ t, v t
  | 0, v => by simp
  | d + 1, v => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, prod_zpow_cyclotomic g (fun t => v t.succ), zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g)]

theorem hbg_kroneckerPow {f : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ} (h : HasWeightEigenbasis f δ w) (d : ℕ) :
    HasWeightEigenbasis (fun g => tupleKroneckerPower d (f g)) δ (fun i => ∑ t, w (i t)) := by
  obtain ⟨U, A, A', hU, hA, h⟩ := h
  refine ⟨U, tupleKroneckerPower d A, tupleKroneckerPower d A', hU, by rw [← kroneckerPow_mul, hA, kroneckerPow_one], fun g hg => ?_⟩
  have e : (diagonal fun i : Fin d → κ => eC g ^ ∑ t, w (i t)) = tupleKroneckerPower d (diagonal fun l => eC g ^ w l) := by
    rw [kroneckerPow_diagonal]; congr 1; funext i; exact (prod_zpow_cyclotomic g _).symm
  rw [kroneckerPow_map, kroneckerPow_map, e, ← kroneckerPow_mul, ← kroneckerPow_mul, h g hg]

theorem hasEigenbasis_one (δ : Γ p) : HasWeightEigenbasis (fun _ => (1 : Matrix κ κ (Qp p))) δ (fun _ => 0) :=
  ⟨⊤, 1, 1, isOpen_univ, one_mul 1, fun g _ => by simp⟩

theorem eigenbasis_equation_transpose_inv {T : Type} [CommRing T] (τ : T →+* T)
    {R R' W V : Matrix κ κ T} {d d' : κ → T} (h1 : R * R' = 1)
    (h2 : W * V = 1) (h3 : diagonal d * diagonal d' = 1) (h : R * W.map τ * diagonal d = W) :
    R'ᵀ * Vᵀ.map τ * diagonal d' = Vᵀ := by
  have a : V * R * W.map τ * diagonal d = 1 := by
    rw [Matrix.mul_assoc V, Matrix.mul_assoc V, h, mul_eq_one_comm.1 h2]
  have b : W.map τ * V.map τ = 1 := by rw [← Matrix.map_mul, h2]; simp
  have c : diagonal d * (V * R) = V.map τ := by
    rw [← mul_one (diagonal d * _), ← b, ← mul_assoc, mul_assoc (diagonal d), mul_eq_one_comm.1 a, one_mul]
  rw [transpose_map, ← c, ← diagonal_transpose d', ← transpose_mul, ← transpose_mul, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 h3, one_mul, mul_assoc, h1, mul_one]

theorem hasWeightEigenbasis_dual {f f' : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ} {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) (hi : ∀ g ∈ H, f g * f' g = 1) (h : HasWeightEigenbasis f δ w) :
    HasWeightEigenbasis (fun g => (f' g)ᵀ) δ (fun l => -w l) := by
  obtain ⟨U, A, A', hU, hA, h⟩ := h
  refine ⟨U ⊓ H, A'ᵀ, Aᵀ, hU.inter hH, by rw [← transpose_mul, hA, transpose_one],
    fun g hg => ?_⟩
  have := eigenbasis_equation_transpose_inv (σC g) (R := (f g).map (cI δ)) (R' := (f' g).map (cI δ))
    (by rw [← Matrix.map_mul, hi g hg.2]; simp) hA (d' := fun l => eC g ^ (-w l))
    (by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext l;
        rw [_root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]) (h g hg.1)
  rw [← transpose_map] at this
  exact this

end
end EichlerShimuraIwahori.WeightEigenbasisDual
end
